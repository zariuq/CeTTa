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
    for (size_t i = 0; i < n; i++)
        *pl_arg_slot(t, i) = args ? args[i] : variable(p);
    return unify(p, x, t);
}
bool pl_structural(Pl *p, Term *t, bool *found) {
    Term *x = pl_arity(t) ? arg(t, 0) : NULL, *y = pl_arity(t) > 1 ? arg(t, 1) : NULL,
         *z = pl_arity(t) > 2 ? arg(t, 2) : NULL;
    *found = true;
    if (pl_swi(p) && (has(t, "compound_name_arguments", 3) || has(t, "compound_name_arity", 3))) {
        bool args = has(t, "compound_name_arguments", 3);
        if (pl_tag(x) != VARIABLE) {
            if (!pl_compound(x))
                return pl_type(p, "compound", x);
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
    *found = false;
    return false;
}
