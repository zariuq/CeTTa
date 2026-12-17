#include "internal.h"

/* An outer findall can save a solution while an inner bagof still
 * has more groups. The two sets of answers have independent lifetimes.
 * Keep one reusable arena per simultaneously open collection. */
typedef struct {
    Term **items;
    size_t len, cap;
} Vector;
struct PlCollector {
    Collector *parent, *next;
    Arena saved;
    size_t depth;
    Term *packet, *output;
    Vector records, representatives;
    bool findall, set;
};
static Collector *open_collection(Pl *p) {
    Collector **slot = p->run.collecting ? &p->run.collecting->next : &p->collections;
    if (!*slot) {
        Collector *c = pl_alloc(&p->db, sizeof(Collector));
        c->parent = p->run.collecting;
        if (!arena_try_init_detached(&c->saved))
            pl_exhausted();
        arena_set_block_growth(&c->saved, 512);
        *slot = c;
    }
    Collector *c = p->run.collecting = *slot;
    c->depth = p->run.depth + 1;
    c->records = c->representatives = (Vector){0};
    return c;
}

/* FINISH_BAG and its successor TRY_BAG occupy the same choice slot.
 * Drop the answers when the last group returns or a cut or throw
 * discards the slot. Normal backtracking needs it until dispatch. */
void pl_prune(Pl *p, size_t depth) {
    while (p->run.collecting && p->run.collecting->depth > depth) {
        Collector *c = p->run.collecting;
        if (p->error == p->memory_error)
            arena_reset_for_reuse(&c->saved, 0, false);
        else
            arena_reset(&c->saved, (ArenaMark){0});
        p->run.collecting = c->parent;
    }
    p->run.depth = depth;
}
size_t pl_collected_bytes(const Collector *active) {
    size_t bytes = 0;
    for (const Collector *c = active; c; c = c->parent)
        bytes += arena_accounted_live_bytes(&c->saved);
    return bytes;
}
void pl_free_collections(Pl *p) {
    for (Collector *c = p->collections; c; c = c->next)
        arena_free(&c->saved);
}

static void append(Collector *c, Vector *v, Term *x) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 8;
        Term **grown = pl_raw(&c->saved, v->cap * sizeof(*grown));
        if (v->len)
            memcpy(grown, v->items, v->len * sizeof(*grown));
        v->items = grown;
    }
    v->items[v->len++] = x;
}
static int compare(Pl *p, Term *a, Term *b, bool key) {
    return key ? pl_compare(p, arg(a, 0), arg(b, 0)) : pl_compare(p, a, b);
}
size_t pl_sort(Pl *p, Term **a, size_t n, bool key, bool unique) {
    if (n < 2)
        return n;
    Term **work = pl_raw(p->heap, n * sizeof(*work));
    for (size_t width = 1; width < n; width *= 2) {
        for (size_t l = 0; l < n; l += 2 * width) {
            size_t mid = l + width < n ? l + width : n, end = l + 2 * width < n ? l + 2 * width : n;
            size_t i = l, j = mid;
            for (size_t k = l; k < end; k++)
                work[k] =
                    (j == end || (i < mid && compare(p, a[i], a[j], key) <= 0)) ? a[i++] : a[j++];
        }
        memcpy(a, work, n * sizeof(*a));
    }
    if (!unique)
        return n;
    size_t used = 1;
    for (size_t i = 1; i < n; i++)
        if (pl_compare(p, a[used - 1], a[i]))
            a[used++] = a[i];
    return used;
}
static bool start(Pl *p, Goal *g) {
    Term *call = deref(g->term), *templ = arg(call, 0), *generator = arg(call, 1);
    bool findall = has(call, "findall", 3);
    Term *key = NULL;
    if (!findall) {
        Term *hidden = templ, *slow = generator;
        size_t depth = 0;
        while (has(generator, "^", 2)) {
            hidden = cons(p, arg(generator, 0), hidden);
            generator = arg(generator, 1);
            if (++depth % 2 == 0)
                slow = arg(slow, 1);
            if (generator == slow)
                return pl_error(p, "representation_error", "cyclic_term", NULL);
        }
        size_t count;
        Term **keys = pl_vars(p, generator, hidden, &count);
        key = functor(p, "$key", count);
        if (count)
            pl_fill(key, 0, keys, count);
        pl_drop(keys);
    }
    if (pl_tag(generator) != FUNCTOR)
        return pl_type(p, "callable", generator);
    generator = pl_goal_term(p, generator);
    Term *output = arg(call, 2);
    if (!generator || !pl_items(p, output, true, NULL, NULL))
        return false;
    Collector *c = open_collection(p);
    c->findall = findall;
    c->set = has(call, "setof", 3);
    c->output = output;
    c->packet = findall ? templ : binary(p, "-", key, templ);
    Goal *done = pl_goal(p, FINISH_BAG, NULL, g->next, g->handler, g->cut);
    done->collector = c;
    pl_choice(p, done);
    Goal *save = pl_goal(p, SAVE_SOLUTION, NULL, NULL, g->handler, p->run.depth);
    save->collector = c;
    p->run.todo = pl_goal(p, pl_opcode(generator), generator, save, g->handler, p->run.depth);
    return true;
}
static bool emit(Pl *p, Goal *g, Collector *c, size_t first) {
    Term **a = c->records.items;
    size_t n = c->records.len;
    if (c->findall) {
        /* Solutions already have disjoint variables. Copy each graph in
         * proof order without building keys or copying a temporary spine. */
        Term *list, **tail = &list;
        for (size_t i = 0; i < n; i++) {
            *tail = cons(p, pl_copy(p, p->heap, a[i], false), NULL);
            tail = pl_arg_slot(*tail, 1);
        }
        *tail = nil(p);
        return unify(p, c->output, list);
    }
    if (!n)
        return false;
    size_t end = first + 1;
    while (end < n && (!compare(p, a[first], a[end], true)))
        end++;
    if (end < n) {
        Goal *more = pl_alternative(p, g, TRY_BAG, g->cut);
        more->retry.data = c;
        more->retry.pos = end;
    }
    Term **items = pl_raw(p->heap, (end - first) * sizeof(Term *));
    for (size_t i = first; i < end; i++)
        items[i - first] = arg(a[i], 1);
    size_t len = end - first;
    if (c->set)
        len = pl_sort(p, items, len, false, true);
    Term *packet = binary(p, "-", arg(a[first], 0), pl_list(p, items, len));
    Term *result = pl_copy(p, p->heap, packet, false);
    return unify(p, arg(c->packet, 0), arg(result, 0)) && unify(p, c->output, arg(result, 1));
}
bool pl_collection(Pl *p, Goal *g) {
    if (g->op == COLLECT)
        return start(p, g);
    Collector *c = g->op == TRY_BAG ? g->retry.data : g->collector;
    if (g->op == SAVE_SOLUTION) {
        Term *packet = pl_copy(p, &c->saved, c->packet, false);
        if (!c->findall) {
            size_t count;
            Term **vars = pl_vars(p, arg(packet, 0), NULL, &count);
            for (size_t i = 0; i < count; i++) {
                if (i == c->representatives.len)
                    append(c, &c->representatives, vars[i]);
                else
                    pl_alias_fresh(vars[i], c->representatives.items[i]);
            }
            pl_drop(vars);
        }
        append(c, &c->records, packet);
        return false;
    }
    if (g->op == FINISH_BAG && !c->findall)
        pl_sort(p, c->records.items, c->records.len, true, false);
    bool success = emit(p, g, c, g->op == TRY_BAG ? g->retry.pos : 0);
    if (p->run.depth < c->depth)
        pl_prune(p, p->run.depth);
    return success;
}
