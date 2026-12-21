#include "internal.h"

/* A grammar consumes the difference between two lists. Translate the
 * source rule once and let phrase/3 use the same expansion for a body
 * supplied at run time. In particular cuts belong to the grammar rule. */
static Term *extend(Pl *p, Term *term, Term *in, Term *out) {
    Name module = NULL;
    if (!(term = pl_strip_module(p, term, &module)))
        return NULL;
    if (!pl_callable(term)) {
        pl_type(p, "callable", term);
        return NULL;
    }
    Term *args[] = {in, out};
    Term *result = pl_extend_arguments(p->heap, term, args, 2);
    if (!result) {
        pl_error(p, "representation_error", "max_arity", NULL);
        return NULL;
    }
    return module ? binary(p, ":", atom(p, module), result) : result;
}

typedef enum { APPLY, EMPTY_ACTION, ACTION, LOOKAHEAD, SEQUENCE, ALTERNATIVE, QUALIFY } Grammar;
static Grammar grammar(Name name, unsigned arity) {
    if (arity == 0) {
        if (!strcmp(name, "{}")) return EMPTY_ACTION;
        if (!strcmp(name, "!")) return ACTION;
    } else if (arity == 1) {
        if (!strcmp(name, "{}")) return ACTION;
        if (!strcmp(name, "\\+")) return LOOKAHEAD;
    } else if (arity == 2) {
        if (!strcmp(name, ",") || !strcmp(name, "->")) return SEQUENCE;
        if (!strcmp(name, ";") || !strcmp(name, "|")) return ALTERNATIVE;
        if (!strcmp(name, ":")) return QUALIFY;
    }
    return APPLY;
}
bool pl_nonterminal(Pl *p, Name name, unsigned arity) {
    return !(arity == 2 && name == p->list_cons) && grammar(name, arity) == APPLY;
}

static Term *expand(Pl *p, Term *t, Term *in, Term *out, unsigned depth) {
    if (depth > 1024) {
        pl_error(p, "resource_error", "goal_depth", NULL);
        return NULL;
    }
    if (pl_tag(t) == VARIABLE) {
        Term *call = functor(p, "phrase", 3);
        *pl_arg_slot(call, 0) = t;
        *pl_arg_slot(call, 1) = in;
        *pl_arg_slot(call, 2) = out;
        return call;
    }
    if (pl_tag(t) == PL_TEXT_STRING)
        t = pl_chars(p, pl_string_spelling(p, t), true);
    if (pl_is_nil(p, t) || pl_is_cell(p, t)) {
        Term **xs;
        size_t n;
        if (!pl_items(p, t, false, &xs, &n))
            return NULL;
        Term *rest = out;
        while (n)
            rest = cons(p, xs[--n], rest);
        return binary(p, "=", in, rest);
    }
    Grammar form = pl_tag(t) == FUNCTOR ? grammar(pl_name(t), pl_arity(t)) : APPLY;
    if (form == EMPTY_ACTION)
        return binary(p, "=", in, out);
    if (form == ACTION)
        return binary(p, ",", pl_arity(t) ? arg(t, 0) : t, binary(p, "=", in, out));
    if (form == LOOKAHEAD) {
        Term *test = expand(p, arg(t, 0), in, variable(p), depth + 1);
        return test ? binary(p, ",", unary(p, "\\+", test), binary(p, "=", in, out)) : NULL;
    }
    if (form == SEQUENCE || form == ALTERNATIVE) {
        bool either = form == ALTERNATIVE;
        Term *mid = either ? NULL : variable(p);
        Term *left = expand(p, arg(t, 0), in, either ? out : mid, depth + 1);
        Term *right = left ? expand(p, arg(t, 1), either ? in : mid, out, depth + 1) : NULL;
        return right ? binary(p, either ? ";" : pl_name(t), left, right) : NULL;
    }
    if (form == QUALIFY) {
        Term *part = expand(p, arg(t, 1), in, out, depth + 1);
        return part ? binary(p, ":", arg(t, 0), part) : NULL;
    }
    return extend(p, t, in, out);
}

Term *pl_expand_dcg(Pl *p, Term *rule) {
    Term *in = variable(p), *out = variable(p);
    Term *head = arg(rule, 0), *push = NULL;
    if (has(head, ",", 2)) {
        push = arg(head, 1);
        head = arg(head, 0);
        if (!pl_items(p, push, false, NULL, NULL))
            return NULL;
    }
    head = extend(p, head, in, out);
    if (!head)
        return NULL;
    Term *rest = push ? variable(p) : out;
    Term *body = expand(p, arg(rule, 1), in, rest, 0);
    if (push && body)
        body = binary(p, ",", body, expand(p, push, out, rest, 0));
    return body ? binary(p, ":-", head, body) : NULL;
}

bool pl_expand_phrase(Pl *p, Term *call, Term *result) {
    if (pl_tag(call) != FUNCTOR || !pl_phrase_call(pl_name(call), pl_arity(call)))
        return false;
    Term *grammar = arg(call, 0);
    if (pl_tag(grammar) == VARIABLE)
        return false;
    Term *out = pl_arity(call) == 3 ? arg(call, 2) : nil(p);
    Term *body = expand(p, grammar, arg(call, 1), out, 0);
    return body && unify(p, result, body);
}

bool pl_phrase(Pl *p, Goal *g) {
    Term *t = deref(g->term), *grammar = arg(t, 0), *in = arg(t, 1);
    Term *out = pl_arity(t) == 3 ? arg(t, 2) : nil(p);
    Name module = NULL;
    Term *plain = pl_strip_module(p, grammar, &module);
    if (!plain)
        return false;
    if (pl_tag(plain) == VARIABLE)
        return pl_instantiation(p);
    Term *lists[] = {in, out};
    for (unsigned i = 0; i < 2; ++i)
        if (pl_tag(lists[i]) != VARIABLE && !pl_is_nil(p, lists[i]) && !pl_is_cell(p, lists[i]))
            return pl_type(p, "list", lists[i]);
    Term *target = expand(p, grammar, in, out, 0);
    if (!target || !(target = pl_goal_term(p, target)))
        return false;
    p->run.todo = pl_goal(p, pl_opcode(p, target), target, g->next, g->handler, p->run.depth);
    return true;
}
