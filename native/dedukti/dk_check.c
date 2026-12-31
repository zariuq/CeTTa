/* The five typing rules of Dedukti, and how terms compute and compare. */
#include "native/dedukti/dk_kernel.h"
#include "native/mam/cetta_mam_context_strengthen.h"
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
    if (k->terms) (void)tc_terms_enable_inline_small(k->terms);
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
    free(k->results);
    free(k->results_of.slots);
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

void dk_forget_results(DkKernel *k) {
    free(k->results_of.slots);
    k->results_of = (TcTermMemo){0};
    k->result_count = 0;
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

/* The terms know the smallest index that is too large, and which indices
 * they have modulo 32. Behind that the parts have to be asked, each once. */
static bool has_index(DkKernel *k, DkTerm t, uint32_t i, TcTermMemo *seen) {
    uint32_t range = 0, slots = 0;
    if (!tc_loose_indices(k->terms, t, &range, &slots)) return !dk_fail(k, DK_LIMIT, "memory");
    if (range <= i || !(slots >> i % 32 & 1)) return false;
    if (range <= 32) return true;
    DkTag op = dk_tag(k, t);
    if (op == DK_VAR) return dk_index(k, t) == i;
    if (op != DK_APP && op != DK_LAM && op != DK_PI) return false;
    if (tc_memo_get(seen, pair(t, i))) return false;
    if (has_index(k, dk_part(k, t, 1), i, seen)) return true;
    if (op == DK_APP ? has_index(k, dk_part(k, t, 2), i, seen) : has_index(k, dk_body(k, t), i + 1, seen)) return true;
    return !tc_memo_put(seen, pair(t, i), 1) && !dk_fail(k, DK_LIMIT, "memory");
}
bool dk_has_index(DkKernel *k, DkTerm t, uint32_t i) {
    TcTermMemo seen = {0};
    bool yes = t && has_index(k, t, i, &seen);
    free(seen.slots);
    return yes;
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
static DkTerm weak_once(DkKernel *k, DkTerm t, const DkSymbol *sum) {
    const uint32_t choices = k->choice_at;
    size_t base = k->top;
    DkTag op;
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
        if (!s || (s == sum && k->top - base == 2)) break;
        if (s->value && k->top - base >= s->needs) { head = s->value; continue; }
        DkTerm next = s->rules || s->unit ? dk_fire(k, s, base) : 0;
        if (!next && k->facts.used) next = by_facts(k, s, head, base);
        if (!next) break;
        head = next;
        if (k->choice_at != choices) {
            /* Other ways lead to this term, too. So it is asked for its results as one of its own. */
            while (head && k->top > base) head = dk_app(k, head, k->stack[--k->top]);
            return head ? dk_weak_part(k, head, sum) : 0;
        }
    }
    while (k->status == DK_ACCEPTED && k->top > base) head = dk_app(k, head, k->stack[--k->top]);
    k->top = base;
    if (k->status != DK_ACCEPTED || !head) return 0;
    if (sum || k->choice_at != choices) return head;    /* another choice can lead elsewhere */
    if (!remember(k, &k->known.weak, t, head)) return 0;
    if (head != t && dk_tag(k, head) == DK_APP && !remember(k, &k->known.weak, head, head)) return 0;
    return head;
}

/* Two results count as one if only their parts differ, and not in what these
 * can become. The results themselves are not computed further. */
static bool one_result(DkKernel *k, DkTerm a, DkTerm b) {
    const DkTag op = dk_tag(k, a);
    if (a == b) return true;
    if (op != dk_tag(k, b)) return false;
    if (op == DK_LAM || op == DK_PI) {
        DkTerm p = dk_part(k, a, 1), q = dk_part(k, b, 1);
        return (p == q || (p != k->nil && q != k->nil && dk_alike(k, p, q))) && dk_alike(k, dk_body(k, a), dk_body(k, b));
    }
    uint32_t m, n;
    if (op != DK_APP || dk_head(k, a, &m) != dk_head(k, b, &n) || m != n) return false;
    for (; m; --m, a = dk_part(k, a, 1), b = dk_part(k, b, 1))
        if (!dk_alike(k, dk_part(k, a, 2), dk_part(k, b, 2))) return false;
    return true;
}

/* What the term becomes in all of its ways, each result once. They are
 * written behind their number. Says where, or zero for a failure. */
static uint32_t all_results(DkKernel *k, DkTerm t, const DkSymbol *sum) {
    const size_t base = k->top;
    const bool chosen = k->chosen, perhaps = k->perhaps;
    uint32_t place = 0;
    struct DkSearch own = dk_search(k);
    do {
        DkTerm w = weak_once(k, t, sum);
        size_t i = base;
        while (i < k->top && k->status == DK_ACCEPTED && !one_result(k, k->stack[i], w)) ++i;
        if (!w || k->status != DK_ACCEPTED || (i == k->top && !dk_push(k, w))) break;
    } while (dk_next_way(k, &own));
    dk_end_search(k, &own);
    const size_t n = k->top - base;
    if (k->status == DK_ACCEPTED && k->result_count + n + 1 > k->result_room) {
        const size_t room = 2 * (k->result_room + n + 1);
        DkTerm *grown = realloc(k->results, room * sizeof *grown);
        if (grown) { k->results = grown; k->result_room = room; }
        else dk_fail(k, DK_LIMIT, "memory");
    }
    if (k->status == DK_ACCEPTED) {
        place = (uint32_t)k->result_count + 1;
        k->results[k->result_count++] = (DkTerm)n;
        memcpy(k->results + k->result_count, k->stack + base, n * sizeof *k->results);
        k->result_count += n;
    }
    k->top = base;
    k->chosen = chosen;
    k->perhaps = perhaps;
    return place;
}

DkTerm dk_weak_part(DkKernel *k, DkTerm t, const DkSymbol *sum) {
    DkTag op = dk_tag(k, t);
    if (op != DK_APP && op != DK_CONST) return t;
    DkTerm known = sum ? 0 : tc_stamped_memo_get(&k->known.weak, t);
    if (known) return known;
    if (!k->every_way) return weak_once(k, t, sum);
    const uint64_t key = pair(sum ? (uint32_t)(sum - k->symbols) + 1 : 0, t);
    uint32_t place = tc_memo_get(&k->results_of, key);
    if (!place) {
        if (!(place = all_results(k, t, sum))) return 0;
        if (!tc_memo_put(&k->results_of, key, place)) { dk_fail(k, DK_LIMIT, "memory"); return 0; }
    }
    const uint32_t n = k->results[place-1];
    return k->results[place + (n > 1 ? dk_choose(k, n) : 0)];
}
DkTerm dk_weak(DkKernel *k, DkTerm t) { return dk_weak_part(k, t, NULL); }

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

/* Two different terms, in the way at hand. */
static bool same_once(DkKernel *k, DkTerm a, DkTerm b) {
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
    return yes;
}

/* ---- Rules that contradict each other ----
 *
 * The first rule of the file fires, and in EVERY_WAY each one that fits. A
 * way is a sequence of choices. Two terms are the same if they are it in some
 * way. That is a question of its own, wherever it comes up: its choices are
 * its own, all of its ways are tried in turn, and then the answer is known.
 * A term that was computed is only remembered if no choice was made for it.
 * So a way that is repeated finds the same choices in the same order. */

uint32_t dk_choose(DkKernel *k, uint32_t of) {
    k->chosen = true;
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
    const struct DkChoice *c = &k->choices[k->choice_at++];
    if (c->of == of) return c->taken;
    dk_fail(k, DK_LIMIT, "a way that is not found again");
    return 0;
}

/* The choices of a question stand behind those of the question around it. */
struct DkSearch dk_search(DkKernel *k) {
    struct DkSearch s = {k->choice_at, k->choice_count};
    k->choice_at = s.base;
    return s;
}
bool dk_next_way(DkKernel *k, const struct DkSearch *s) {
    if (k->status != DK_ACCEPTED) return false;
    while (k->choice_count > s->base && k->choices[k->choice_count-1].taken + 1 == k->choices[k->choice_count-1].of)
        --k->choice_count;
    if (k->choice_count == s->base) return false;
    ++k->choices[k->choice_count-1].taken;
    k->choice_at = s->base;
    return true;
}
void dk_end_search(DkKernel *k, const struct DkSearch *s) {
    k->choice_count = s->base;
    k->choice_at = s->at;
}

static bool same_in_some_way(DkKernel *k, DkTerm a, DkTerm b) {
    struct DkSearch own = dk_search(k);
    bool yes;
    do {
        k->chosen = false;
        yes = same_once(k, a, b);
    } while (!yes && dk_next_way(k, &own));
    dk_end_search(k, &own);
    return yes;
}

bool dk_same(DkKernel *k, DkTerm a, DkTerm b) {
    if (!a || !b) return false;
    if (a == b) return true;
    uint64_t key = a < b ? pair(a, b) : pair(b, a);
    uint32_t known = tc_stamped_memo_get(&k->known.compared, key);
    if (!known) {
        if (!dk_tick(k)) return false;
        const bool chosen = k->chosen, perhaps = k->perhaps;
        bool yes = k->every_way ? same_in_some_way(k, a, b) : same_once(k, a, b);
        known = !yes ? DK_APART : k->chosen ? DK_SAME_BY_CHOICE : DK_SAME;
        k->chosen = chosen;
        k->perhaps = perhaps;
        if (k->status != DK_ACCEPTED || !remember(k, &k->known.compared, key, known)) return false;
    }
    if (known == DK_SAME_BY_CHOICE) k->chosen = k->perhaps = true;
    return known != DK_APART;
}

static void change_way(DkKernel *k) {
    DkKnown known = k->known;
    k->known = k->other;
    k->other = known;
    k->every_way = !k->every_way;
}
static bool same_by_first(DkKernel *k, DkTerm a, DkTerm b) {
    change_way(k);
    bool yes = dk_same(k, a, b);
    change_way(k);
    return yes;
}

bool dk_same_anyway(DkKernel *k, DkTerm a, DkTerm b) {
    const bool chosen = k->chosen, perhaps = k->perhaps;
    k->chosen = false;
    const bool yes = dk_same(k, a, b) && !k->chosen;
    k->chosen = chosen;
    k->perhaps = perhaps;
    return yes;
}

/* Whether the ways of A have to be gone and those of B, too. The first pass
 * takes the first rules at their word. This is right if the rules do not
 * contradict each other, and then a sum needs no search through all orders. */
bool dk_alike(DkKernel *k, DkTerm a, DkTerm b) {
    return a == b || (k->strict ? dk_same_anyway(k, a, b) : same_by_first(k, a, b));
}

/* The strict pass comes only if the first one met rules that compete. */
static DkTerm in_some_way(DkKernel *k, DkTerm a, DkTerm b) {
    DkTerm answer = 0;
    if (k->status != DK_ACCEPTED || k->every_way || !dk_rules_overlap(k)) return 0;
    change_way(k);
    for (;;) {
        if (b) answer = dk_same(k, a, b) ? a : 0;
        else {
            struct DkSearch own = dk_search(k);
            do answer = dk_weak(k, a);
            while ((!answer || dk_tag(k, answer) != DK_PI) && (answer = 0, dk_next_way(k, &own)));
            dk_end_search(k, &own);
        }
        if (answer || k->status != DK_ACCEPTED || k->strict || !k->compete) break;
        k->strict = true;
        dk_forget(&k->known);
        dk_forget_results(k);
    }
    change_way(k);
    return answer;
}

bool dk_equal(DkKernel *k, DkTerm a, DkTerm b) {
    return dk_same(k, a, b) || (a && b && in_some_way(k, a, b));
}

DkTerm dk_product(DkKernel *k, DkTerm t) {
    DkTerm w = dk_weak(k, t);
    return !w || dk_tag(k, w) == DK_PI ? w : in_some_way(k, t, 0);
}

/* ---- Typing ---- */

enum { DK_SEEN_MARK = DK_VAR, DK_LOCAL_ARGS = 64 };

static const CettaMamStrengthenPolicy DK_STRENGTHEN_POLICY = {
    .hint_threshold = 32u,
    .full_threshold = 96u
};

static bool closed(const DkKernel *k, DkTerm t) {
    uint32_t range = 0, slots = 0;
    return tc_loose_indices(k->terms, t, &range, &slots) && !range;
}

/* Exact minimum free de Bruijn index of an open term (returns UINT32_MAX if closed
 * or 0 immediately on any index 0). Used only when range > 32 where the 32-bit
 * modulo-32 loose-index mask aliases index 32 onto bit 0. */
static uint32_t dk_min_free_rec(const DkKernel *k, DkTerm t, uint32_t cutoff, TcTermMemo *seen) {
    uint32_t range = 0, slots = 0;
    if (!tc_loose_indices(k->terms, t, &range, &slots)) return 0;
    if (range <= cutoff) return UINT32_MAX;
    uint64_t key = pair(t, cutoff);
    uint32_t cached = tc_memo_get(seen, key);
    if (cached) return cached - 1u;
    DkTag op = dk_tag(k, t);
    uint32_t best = UINT32_MAX;
    if (op == DK_VAR) {
        uint32_t idx = dk_index(k, t);
        best = idx >= cutoff ? idx - cutoff : UINT32_MAX;
    } else if (op == DK_APP) {
        best = dk_min_free_rec(k, dk_part(k, t, 1), cutoff, seen);
        if (best > 0) {
            uint32_t b2 = dk_min_free_rec(k, dk_part(k, t, 2), cutoff, seen);
            if (b2 < best) best = b2;
        }
    } else if (op == DK_LAM || op == DK_PI) {
        DkTerm dom = dk_part(k, t, 1);
        if (dom != k->nil) best = dk_min_free_rec(k, dom, cutoff, seen);
        if (best > 0 && cutoff < UINT32_MAX) {
            uint32_t b2 = dk_min_free_rec(k, dk_body(k, t), cutoff + 1u, seen);
            if (b2 < best) best = b2;
        }
    } else if (op != DK_TYPE && op != DK_KIND && op != DK_CONST) {
        return 0;
    }
    if (best < UINT32_MAX - 1u) (void)tc_memo_put(seen, key, best + 1u);
    return best;
}

static uint32_t dk_unused_binders(const DkKernel *k, DkTerm t, uint32_t range, uint32_t slots) {
    uint32_t fast = cetta_mam_unused_binders_1(range, slots, 31u);
    if (range <= 32u) return fast;
    TcTermMemo seen = {0};
    uint32_t exact = dk_min_free_rec(k, t, 0, &seen);
    free(seen.slots);
    if (exact == UINT32_MAX) return 0;
    return exact > fast ? exact : fast;
}

static bool dk_has_lam_arg(const DkKernel *k, DkTerm t) {
    for (DkTerm at = t; dk_tag(k, at) == DK_APP; at = dk_part(k, at, 1)) {
        DkTag aop = dk_tag(k, dk_part(k, at, 2));
        if (aop == DK_LAM || aop == DK_PI) return true;
    }
    return false;
}

/* Best-effort structural unshift by `amount` at binder cutoff `cutoff`.
 * Uses a tiny inline cache before allocating a heap memo, so unbranched spines
 * unshift with zero malloc/free overhead. Returns 0 without raising a kernel
 * refusal if any free variable < cutoff + amount is seen. */
typedef struct {
    uint64_t keys[32];
    DkTerm vals[32];
    uint32_t used;
    TcTermMemo overflow;
} DkUnshiftCache;

static DkTerm dk_unshift_get(const DkUnshiftCache *c, uint64_t key) {
    if (c->overflow.slots) return tc_memo_get(&c->overflow, key);
    for (uint32_t i = 0; i < c->used; ++i)
        if (c->keys[i] == key) return c->vals[i];
    return 0;
}

static bool dk_unshift_put(DkUnshiftCache *c, uint64_t key, DkTerm val) {
    if (c->overflow.slots) return tc_memo_put(&c->overflow, key, val);
    if (c->used < 32u) {
        c->keys[c->used] = key;
        c->vals[c->used] = val;
        ++c->used;
        return true;
    }
    for (uint32_t i = 0; i < c->used; ++i)
        if (!tc_memo_put(&c->overflow, c->keys[i], c->vals[i])) return false;
    return tc_memo_put(&c->overflow, key, val);
}

static DkTerm dk_unshift_rec(DkKernel *k, DkTerm t, uint32_t cutoff, uint32_t amount, DkUnshiftCache *memo) {
    uint32_t range = 0, slots = 0;
    if (tc_loose_indices(k->terms, t, &range, &slots) && range <= cutoff) return t;
    uint64_t key = pair(t, cutoff);
    DkTerm hit = dk_unshift_get(memo, key);
    if (hit) return hit;
    DkTag op = dk_tag(k, t);
    DkTerm out = 0;
    if (op == DK_VAR) {
        uint32_t idx = dk_index(k, t);
        if (idx < cutoff) out = t;
        else if (idx < cutoff + amount) return 0;
        else out = dk_var(k, idx - amount);
    } else if (op == DK_APP) {
        DkTerm f0 = dk_part(k, t, 1), x0 = dk_part(k, t, 2);
        DkTerm f1 = dk_unshift_rec(k, f0, cutoff, amount, memo);
        if (!f1) return 0;
        DkTerm x1 = dk_unshift_rec(k, x0, cutoff, amount, memo);
        if (!x1) return 0;
        out = (f1 == f0 && x1 == x0) ? t : dk_app(k, f1, x1);
    } else if (op == DK_LAM || op == DK_PI) {
        if (cutoff == UINT32_MAX) return 0;
        DkTerm d0 = dk_part(k, t, 1), b0 = dk_body(k, t);
        DkTerm d1 = d0 == k->nil ? k->nil : dk_unshift_rec(k, d0, cutoff, amount, memo);
        if (!d1) return 0;
        DkTerm b1 = dk_unshift_rec(k, b0, cutoff + 1u, amount, memo);
        if (!b1) return 0;
        if (d1 == d0 && b1 == b0) out = t;
        else out = op == DK_PI ? dk_pi(k, d1, b1) : dk_lam(k, d1 == k->nil ? 0 : d1, b1);
    } else if (op == DK_TYPE || op == DK_KIND || op == DK_CONST) {
        out = t;
    } else {
        return 0;
    }
    if (!out || !dk_unshift_put(memo, key, out)) return 0;
    return out;
}

static DkTerm dk_unshift(DkKernel *k, DkTerm t, uint32_t amount) {
    if (!amount) return t;
    DkUnshiftCache memo = {0};
    DkTerm out = dk_unshift_rec(k, t, 0, amount, &memo);
    free(memo.overflow.slots);
    return out;
}

static inline TcBinderPlace dk_place_term(DkTerm t) {
    return (TcBinderPlace){t, NULL, 0, 0, 0};
}

/* Shared MAM two-tier context strengthening for Dedukti: peels unused inner binders
 * via cetta_mam_unused_binders_1, preferring O(1) verified tc_binder_shift_origin hints
 * and falling back to structural unshift for non-continuation calls once work passes threshold. */
static bool dk_try_strengthen(DkKernel *k, DkTerm context, DkTerm t,
                              CettaMamStrengthenMode mode,
                              DkTerm *base_ctx_out, DkTerm *base_t_out,
                              uint32_t *peeled_out) {
    if (context == k->nil || mode == CETTA_MAM_STRENGTHEN_SKIP) return false;
    uint32_t range = 0, slots = 0;
    if (!tc_loose_indices(k->terms, t, &range, &slots) || !range) return false;
    uint32_t unused = cetta_mam_unused_binders_1(range, slots, 31u);
    if (!unused && range <= 32u) return false;
    /* Tier 1: O(1) shift-origin hint verified by forward shift agreement. */
    uint32_t orig_amt = 0;
    DkTerm orig = tc_binder_shift_origin(k->binder, k->terms, t, &orig_amt);
    if (orig && orig_amt > 0) {
        uint32_t max_u = unused ? unused : dk_unused_binders(k, t, range, slots);
        if (orig_amt <= max_u) {
            DkTerm ctx = context;
            uint32_t peeled = 0;
            while (peeled < orig_amt && dk_tag(k, ctx) == DK_SCOPE) {
                ctx = dk_part(k, ctx, 1);
                ++peeled;
            }
            if (peeled == orig_amt &&
                tc_binder_places_agree_live(k->binder, (TcBinderPlace){orig, NULL, 0, 0, orig_amt},
                                            dk_place_term(t))) {
                *base_ctx_out = ctx;
                *base_t_out = orig;
                *peeled_out = peeled;
                return true;
            }
        }
    }
    if (mode != CETTA_MAM_STRENGTHEN_FULL_UNSHIFT) return false;
    /* Avoid O(B^2) cloning of binder-introducing continuation spines (step e (y => ...)). */
    DkTag op = dk_tag(k, t);
    if (op != DK_APP || dk_has_lam_arg(k, t)) return false;
    unused = dk_unused_binders(k, t, range, slots);
    if (!unused) return false;
    /* Tier 2: Structural unshift across all available unused binders. */
    DkTerm ctx = context;
    uint32_t peeled = 0;
    while (peeled < unused && dk_tag(k, ctx) == DK_SCOPE) {
        ctx = dk_part(k, ctx, 1);
        ++peeled;
    }
    if (!peeled) return false;
    DkTerm base_t = dk_unshift(k, t, peeled);
    if (!base_t) return false;
    *base_ctx_out = ctx;
    *base_t_out = base_t;
    *peeled_out = peeled;
    return true;
}

static DkTerm dk_materialize_place(DkKernel *k, TcBinderPlace place) {
    return !place.count && !place.lift ? place.body : made(k, tc_binder_materialize_place(k->binder, place));
}

static bool dk_equal_place(DkKernel *k, TcBinderPlace a, TcBinderPlace b, bool *syntactic) {
    if (syntactic) *syntactic = false;
    if (tc_binder_places_agree_live(k->binder, a, b)) {
        if (syntactic) *syntactic = true;
        return true;
    }
    DkTerm am = dk_materialize_place(k, a);
    DkTerm bm = am ? dk_materialize_place(k, b) : 0;
    return am && bm && dk_equal(k, am, bm);
}

static DkTerm dk_lookup_variable_type(DkKernel *k, DkTerm context, uint32_t index) {
    DkTerm at = context;
    for (uint32_t i = 0; dk_tag(k, at) == DK_SCOPE; ++i, at = dk_part(k, at, 1))
        if (i == index) return dk_part(k, at, 2);
    dk_fail(k, DK_REFUSED, "a variable without a binder");
    return 0;
}

DkTerm dk_type_of_variable(DkKernel *k, DkTerm context, uint32_t index) {
    DkTerm raw = dk_lookup_variable_type(k, context, index);
    return raw ? dk_shift(k, raw, index + 1) : 0;
}

static bool dk_has_type_place(DkKernel *k, DkTerm context, DkTerm *term, TcBinderPlace expected);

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

/* Shared spine-checking core for calls. Arguments are held in a stable buffer
 * so TcBinderPlace pointers never alias reallocations of k->stack. When
 * expected is non-null, the return type is compared directly as a place
 * without materializing the instantiated result type. */
static bool check_call_spine(DkKernel *k, DkTerm context, DkTerm *call,
                             const TcBinderPlace *expected, DkTerm *out_type, bool *syntactic_out) {
    uint32_t n;
    DkTerm t = *call, head = dk_head(k, t, &n), f = head;
    DkTerm type = dk_infer(k, context, &f);
    if (!type) return false;
    DkTerm local_args[DK_LOCAL_ARGS];
    DkTerm *args = n <= DK_LOCAL_ARGS ? local_args : malloc((size_t)n * sizeof *args);
    if (!args) return dk_fail(k, DK_LIMIT, "memory");
    for (uint32_t i = n; i; --i, t = dk_part(k, t, 1)) args[i - 1] = dk_part(k, t, 2);
    uint32_t from = 0;
    bool changed = f != head;
    for (uint32_t i = 0; type && i < n; ++i) {
        if (dk_tag(k, type) != DK_PI) {
            type = dk_instantiate(k, type, args + from, i - from);
            from = i;
            if (!type || !(type = dk_product(k, type))) {
                dk_fail(k, DK_REFUSED, "something that is no function gets an argument");
                type = 0;
                break;
            }
        }
        TcBinderPlace dom_place = {dk_part(k, type, 1), args + from, i - from, 0, 0};
        DkTerm argument = args[i];
        if (!dk_has_type_place(k, context, &argument, dom_place)) { type = 0; break; }
        changed |= argument != args[i];
        args[i] = argument;
        type = dk_body(k, type);
    }
    bool ok = false;
    if (type) {
        if (expected) {
            TcBinderPlace ret_place = {type, args + from, n - from, 0, 0};
            ok = dk_equal_place(k, ret_place, *expected, syntactic_out) ||
                 dk_fail(k, DK_REFUSED, "a term has another type than expected");
        } else {
            type = dk_instantiate(k, type, args + from, n - from);
            ok = type != 0;
            if (out_type) *out_type = type;
        }
    }
    if (ok && changed) {
        for (uint32_t i = 0; f && i < n; ++i) f = dk_app(k, f, args[i]);
        if (!f) ok = false;
        else *call = f;
    }
    if (args != local_args) free(args);
    return ok;
}

static DkTerm infer_call(DkKernel *k, DkTerm context, DkTerm *call) {
    DkTerm type = 0;
    return check_call_spine(k, context, call, NULL, &type, NULL) ? type : 0;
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
    if (type && type != DK_SEEN_MARK) {
        DkTerm full = k->known.completed.used ? tc_memo_get(&k->known.completed, pair(context, t)) : 0;
        if (full) *term = full;
        return type;
    }
    if (context != k->nil) {
        DkTerm base_ctx = 0, base_t = 0;
        uint32_t peeled = 0;
        CettaMamStrengthenMode mode = cetta_mam_strengthen_mode(DK_STRENGTHEN_POLICY, k->work);
        if (dk_try_strengthen(k, context, t, mode, &base_ctx, &base_t, &peeled) && peeled > 0) {
            DkTerm base_mut = base_t;
            DkTerm base_type = dk_infer(k, base_ctx, &base_mut);
            if (!base_type) return 0;
            type = dk_shift(k, base_type, peeled);
            if (base_mut != base_t) *term = dk_shift(k, base_mut, peeled);
            if (!type || !*term) return 0;
            if (!tc_memo_put(&k->known.inferred, pair(context, t), type) ||
                (*term != t && !tc_memo_put(&k->known.completed, pair(context, t), *term)))
                dk_fail(k, DK_LIMIT, "memory");
            return type;
        }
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

static bool dk_has_type_place(DkKernel *k, DkTerm context, DkTerm *term, TcBinderPlace expected) {
    const DkTerm t = *term;
    if (!t || !expected.body || !dk_tick(k)) return false;
    DkTag op = dk_tag(k, t);
    if (op == DK_LAM) {
        TcBinderPlace prod = expected;
        if (dk_tag(k, prod.body) == DK_VAR) {
            uint32_t idx = dk_index(k, prod.body);
            if (prod.count && idx >= prod.cut && idx - prod.cut < prod.count &&
                prod.cut <= UINT32_MAX - prod.lift) {
                prod = (TcBinderPlace){
                    prod.arguments[prod.count - 1u - (idx - prod.cut)],
                    NULL, 0, 0, prod.cut + prod.lift
                };
            }
        }
        if (dk_tag(k, prod.body) != DK_PI || prod.cut == UINT32_MAX) {
            DkTerm mat = dk_materialize_place(k, prod);
            DkTerm concrete = mat ? dk_product(k, mat) : 0;
            if (!concrete) return dk_fail(k, DK_REFUSED, "a function stands where none is expected");
            prod = dk_place_term(concrete);
        }
        TcBinderPlace pdom = {dk_part(k, prod.body, 1), prod.arguments, prod.count, prod.cut, prod.lift};
        TcBinderPlace pcod = {dk_body(k, prod.body), prod.arguments, prod.count, prod.cut + 1u, prod.lift};
        DkTerm domain = dk_part(k, t, 1), body = dk_body(k, t), ctx_dom = 0;
        if (domain == k->nil) {
            domain = dk_materialize_place(k, pdom);
            if (!domain) return false;
            ctx_dom = domain;
        } else {
            if (!is_type(k, context, &domain)) return false;
            if (tc_binder_places_agree_live(k->binder, dk_place_term(domain), pdom)) {
                ctx_dom = domain;
            } else {
                DkTerm pdom_mat = dk_materialize_place(k, pdom);
                if (!pdom_mat) return false;
                if (!dk_equal(k, domain, pdom_mat))
                    return dk_fail(k, DK_REFUSED, "a function has another domain than its type");
                ctx_dom = pdom_mat;
            }
        }
        DkTerm inner = dk_extend(k, context, ctx_dom);
        if (!inner || !dk_has_type_place(k, inner, &body, pcod)) return false;
        return domain == dk_part(k, t, 1) && body == dk_body(k, t) ? true : (*term = dk_lam(k, domain, body)) != 0;
    }
    if (op == DK_VAR) {
        uint32_t idx = dk_index(k, t);
        if (idx < UINT32_MAX) {
            DkTerm raw = dk_lookup_variable_type(k, context, idx);
            if (!raw) return false;
            TcBinderPlace var_place = {raw, NULL, 0, 0, idx + 1u};
            return dk_equal_place(k, var_place, expected, NULL) ||
                   dk_fail(k, DK_REFUSED, "a term has another type than expected");
        }
    } else if (op == DK_CONST) {
        const DkSymbol *s = symbol_of(k, t);
        if (!s || !s->type) return dk_fail(k, DK_REFUSED, "the type of a variable of the rule stays open");
        return dk_equal_place(k, dk_place_term(s->type), expected, NULL) ||
               dk_fail(k, DK_REFUSED, "a term has another type than expected");
    } else if (op == DK_TYPE) {
        return dk_equal_place(k, dk_place_term(k->kind), expected, NULL) ||
               dk_fail(k, DK_REFUSED, "a term has another type than expected");
    } else if (op == DK_APP) {
        DkTerm ctx_key = context != k->nil && closed(k, t) ? k->nil : context;
        DkTerm known = tc_memo_get(&k->known.inferred, pair(ctx_key, t));
        if (known && known != DK_SEEN_MARK) {
            DkTerm full = k->known.completed.used ? tc_memo_get(&k->known.completed, pair(ctx_key, t)) : 0;
            if (full) *term = full;
            return dk_equal_place(k, dk_place_term(known), expected, NULL) ||
                   dk_fail(k, DK_REFUSED, "a term has another type than expected");
        }
        if (!known && ctx_key != k->nil) {
            CettaMamStrengthenMode mode = cetta_mam_strengthen_mode(DK_STRENGTHEN_POLICY, k->work);
            DkTerm base_ctx = 0, base_t = 0;
            uint32_t peeled = 0;
            if (dk_try_strengthen(k, ctx_key, t, mode, &base_ctx, &base_t, &peeled) && peeled > 0) {
                DkTerm base_mut = base_t;
                DkTerm base_type = dk_infer(k, base_ctx, &base_mut);
                if (!base_type) return false;
                if (base_mut != base_t) {
                    *term = dk_shift(k, base_mut, peeled);
                    if (!*term) return false;
                }
                TcBinderPlace lifted = {base_type, NULL, 0, 0, peeled};
                return dk_equal_place(k, lifted, expected, NULL) ||
                       dk_fail(k, DK_REFUSED, "a term has another type than expected");
            }
        }
        if (!known) {
            bool syntactic = false;
            if (!check_call_spine(k, ctx_key, term, &expected, NULL, &syntactic)) return false;
            DkTerm record = syntactic && !expected.count && !expected.lift ? expected.body : DK_SEEN_MARK;
            if (!tc_memo_put(&k->known.inferred, pair(ctx_key, t), record))
                return dk_fail(k, DK_LIMIT, "memory");
            if (record != DK_SEEN_MARK && *term != t &&
                !tc_memo_put(&k->known.completed, pair(ctx_key, t), *term))
                return dk_fail(k, DK_LIMIT, "memory");
            return true;
        }
        /* Second visit to a shared call DAG node: materialize its inferred type once. */
    }
    DkTerm found = dk_infer(k, context, term);
    return found && (dk_equal_place(k, dk_place_term(found), expected, NULL) ||
                     dk_fail(k, DK_REFUSED, "a term has another type than expected"));
}

bool dk_has_type(DkKernel *k, DkTerm context, DkTerm *term, DkTerm type) {
    return type && dk_has_type_place(k, context, term, dk_place_term(type));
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
