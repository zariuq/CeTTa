#include "internal.h"

/* Detect a cycle of list tails without imposing acyclicity on the elements. */
Term *pl_list_tail(Term *x, size_t *count, bool swi) {
    Term *slow = x;
    size_t n = 0;
    while (has(x, swi ? "[|]" : ".", 2)) {
        x = arg(x, 1);
        if (++n % 2 == 0)
            slow = arg(slow, 1);
        if (x == slow)
            return NULL;
    }
    if (count)
        *count = n;
    return pl_tag(x) == VARIABLE || (swi ? pl_tag(x) == PL_NIL : has(x, "[]", 0)) ? x : NULL;
}
bool pl_items(Pl *p, Term *x, bool open, Term ***items, size_t *count) {
    size_t n;
    Term *start = x, *tail = pl_list_tail(x, &n, pl_swi(p));
    if (!tail)
        return pl_type(p, "list", x);
    if (!open && pl_tag(tail) == VARIABLE)
        return pl_instantiation(p);
    if (count)
        *count = n;
    if (items) {
        *items = pl_raw(p->heap, (n + 1) * sizeof(Term *));
        for (size_t i = 0; i < n; i++) {
            (*items)[i] = arg(start, 0);
            start = arg(start, 1);
        }
    }
    return true;
}
static bool construct(Pl *p, Term *x, Term *name, size_t n, Term **args) {
    if (pl_tag(name) == VARIABLE)
        return pl_instantiation(p);
    if (pl_compound(name))
        return pl_type(p, n ? "atom" : "atomic", name);
    if (!n)
        return unify(p, x, name);
    if (!is_atom(name))
        return pl_type(p, "atom", name);
    if (n > PL_MAX_ARITY)
        return pl_error(p, "representation_error", "max_arity", NULL);
    Term *t = functor(p, pl_name(name), n);
    for (size_t i = 0; i < n; i++) {
        *pl_arg_slot(t, i) = args ? args[i] : variable(p);
        if (!args && pl_swi(p))
            pl_locate(t, i);
    }
    return unify(p, x, t);
}
bool pl_structural(Pl *p, Goal *g, bool *found) {
    Term *t = deref(g->term);
    Term *x = pl_arity(t) ? arg(t, 0) : NULL, *y = pl_arity(t) > 1 ? arg(t, 1) : NULL,
         *z = pl_arity(t) > 2 ? arg(t, 2) : NULL;
    *found = true;
    if (pl_swi(p) && (has(t, "compound_name_arguments", 3) || has(t, "compound_name_arity", 3))) {
        bool args = has(t, "compound_name_arguments", 3);
        if (pl_tag(x) != VARIABLE) {
            if (!pl_compound(x))
                return pl_type(p, "compound", x);
            if (args && !pl_items(p, z, true, NULL, NULL))
                return false;
            return unify(p, y, atom(p, pl_name(x))) &&
                   unify(p, z, args ? pl_list(p, pl_children(x), pl_arity(x))
                                    : integer(p, pl_arity(x)));
        }
        if (!is_atom(y))
            return pl_type(p, "atom", y);
        Term **items = NULL;
        size_t n;
        if (args) {
            if (!pl_items(p, z, false, &items, &n))
                return false;
        } else {
            if (pl_tag(z) != INTEGER)
                return pl_type(p, "integer", z);
            if (pl_i64(z) < 0)
                return pl_domain(p, "not_less_than_zero", z);
            n = pl_i64(z);
        }
        return n ? construct(p, x, y, n, items) : unify(p, x, pl_application(p, pl_name(y), 0));
    }
    if (has(t, "subsumes_term", 2)) {
        /* pl_subsumes makes exactly one call to the cell unifier. */
        PL_OBSERVE(p, PL_SEEN_CELL_UNIFY);
        return pl_subsumes(p, x, y);
    }
    if (has(t, "ground", 1) || has(t, "term_variables", 2)) {
        if (y && !pl_items(p, y, true, NULL, NULL))
            return false;
        size_t count;
        Term **vars = pl_vars(p, x, NULL, &count);
        bool ok = y ? unify(p, y, pl_list(p, vars, count)) : !count;
        pl_drop(vars);
        return ok;
    }
    if (has(t, "arg", 3)) {
        if (pl_tag(x) == VARIABLE || pl_tag(y) == VARIABLE)
            return pl_instantiation(p);
        if (pl_tag(x) != INTEGER)
            return pl_type(p, "integer", x);
        if (!pl_compound(y))
            return pl_type(p, "compound", y);
        if (pl_i64(x) < 0)
            return pl_domain(p, "not_less_than_zero", x);
        if (pl_i64(x) <= 0 || pl_i64(x) > pl_arity(y))
            return false;
        PL_OBSERVE(p, PL_SEEN_CELL_UNIFY);
        return pl_unify_argument(p, t, 2, z, arg(y, pl_i64(x) - 1), false);
    }
    if (x && pl_tag(x) == PL_NULLARY && (has(t, "functor", 3) || has(t, "=..", 2)))
        return pl_domain(p, "compound_non_zero_arity", x);
    if (has(t, "functor", 3)) {
        if (pl_tag(x) != VARIABLE)
            return unify(p, y, pl_arity(x) ? atom(p, pl_name(x)) : x) &&
                   unify(p, z, integer(p, pl_arity(x)));
        if (pl_tag(y) == VARIABLE || pl_tag(z) == VARIABLE)
            return pl_instantiation(p);
        if (pl_tag(z) != INTEGER)
            return pl_type(p, "integer", z);
        if (pl_i64(z) < 0)
            return pl_domain(p, "not_less_than_zero", z);
        if (pl_compound(y))
            return pl_type(p, "atomic", y);
        return construct(p, x, y, pl_i64(z), NULL);
    }
    if (has(t, "=..", 2)) {
        if (pl_tag(x) != VARIABLE) {
            size_t len;
            Term *tail = pl_list_tail(y, &len, pl_swi(p));
            if (!tail)
                return pl_type(p, "list", y);
            if (len && pl_tag(tail) != VARIABLE) {
                Term *head = arg(y, 0);
                if (len == 1 && pl_compound(head))
                    return pl_type(p, "atomic", head);
                if (len > 1 && pl_tag(head) != VARIABLE && !is_atom(head))
                    return pl_type(p, "atom", head);
            }
            return unify(p, y,
                         cons(p, pl_arity(x) ? atom(p, pl_name(x)) : x,
                              pl_list(p, pl_children(x), pl_arity(x))));
        }
        Term **args;
        size_t n;
        if (!pl_items(p, y, false, &args, &n))
            return false;
        if (!n)
            return pl_domain(p, "non_empty_list", y);
        return construct(p, x, args[0], n - 1, args + 1);
    }
    if (has(t, "sort", 2) || has(t, "keysort", 2) || (pl_swi(p) && has(t, "msort", 2))) {
        Term **items;
        size_t n;
        bool keys = has(t, "keysort", 2);
        if (!pl_items(p, x, false, &items, &n) || !pl_items(p, y, true, NULL, NULL))
            return false;
        if (keys) {
            for (size_t i = 0; i < n; i++)
                if (!has(items[i], "-", 2))
                    return pl_type(p, "pair", items[i]);
            for (Term *ys = y; pl_is_cell(p, ys); ys = arg(ys, 1)) {
                Term *item = arg(ys, 0);
                if (pl_tag(item) != VARIABLE && !has(item, "-", 2))
                    return pl_type(p, "pair", item);
            }
        }
        n = pl_sort(p, items, n, keys, has(t, "sort", 2));
        return unify(p, y, pl_list(p, items, n));
    }
    if (has(t, "compare", 3)) {
        if (pl_tag(x) != VARIABLE) {
            if (!is_atom(x))
                return pl_type(p, "atom", x);
            if (!has(x, "<", 0) && !has(x, "=", 0) && !has(x, ">", 0))
                return pl_domain(p, "order", x);
        }
        int cmp = pl_compare(p, y, z);
        return unify(p, x, atom(p, cmp < 0 ? "<" : cmp > 0 ? ">" : "="));
    }
    if (has(t, "false", 0))
        return false;
    if (!strcmp(pl_name(t), "call") && pl_arity(t) >= 2 && pl_arity(t) <= 8) {
        Name module = NULL;
        if (pl_swi(p) && !(x = pl_strip_module(p, x, &module)))
            return false;
        if (!pl_callable(x))
            return pl_type(p, "callable", x);
        Term *target = pl_extend_call(p->heap, x, t);
        if (!target)
            return pl_error(p, "representation_error", "max_arity", NULL);
        /* call/N strips the lexical module before extending its target.
         * An extended functor named : therefore denotes the procedure. */
        if (pl_swi(p) && has(target, ":", 2)) {
            Term *pi = pl_indicator(p, pl_name(target), 2);
            return pl_error(p, "existence_error", "procedure",
                            module ? binary(p, ":", atom(p, module), pi) : pi);
        }
        target = pl_goal_term(p, target);
        if (module && target)
            target = pl_module_body(p, module, target);
        if (!target)
            return false;
        p->run.todo = pl_goal(p, pl_opcode(p, target), target, g->next, g->handler, p->run.depth);
        return true;
    }
    *found = false;
    return false;
}
