#include "internal.h"

/* A grammar consumes the difference between two lists. Translate the
 * source rule once and let phrase/3 use the same expansion for a body
 * supplied at run time. In particular cuts belong to the grammar rule. */
static Term *extend(Pl *p, Term *term, Term *in, Term *out) {
    Name module = NULL;
    bool qualified = has(term, ":", 2);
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
    return qualified ? binary(p, ":", atom(p, module ? module : "user"), result) : result;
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
        if (!strcmp(name, ",") || !strcmp(name, "->") || !strcmp(name, "*->")) return SEQUENCE;
        if (!strcmp(name, ";") || !strcmp(name, "|")) return ALTERNATIVE;
        if (!strcmp(name, ":")) return QUALIFY;
    }
    return APPLY;
}
bool pl_nonterminal(Pl *p, Name name, unsigned arity) {
    return !(arity == 2 && name == p->list_cons) && !(!arity && name == p->list_nil) &&
           grammar(name, arity) == APPLY;
}

static Term *expand(Pl *, Term *, Term *, Term *, unsigned);
/* The body of anything but a sequence or an alternative. */
static Term *expand_part(Pl *p, Term *t, Term *in, Term *out, unsigned depth) {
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
        return unify(p, out, in) ? atom(p, "true") : NULL;
    if (form == ACTION)
        return binary(p, ",", pl_arity(t) ? arg(t, 0) : t, binary(p, "=", out, in));
    if (form == LOOKAHEAD) {
        Term *test = expand(p, arg(t, 0), in, variable(p), depth + 1);
        return test ? binary(p, ",", unary(p, "\\+", test), binary(p, "=", out, in)) : NULL;
    }
    if (form == QUALIFY) {
        Term *part = expand(p, arg(t, 1), in, out, depth + 1);
        return part ? binary(p, ":", arg(t, 0), part) : NULL;
    }
    return extend(p, t, in, out);
}
static Term *expand(Pl *p, Term *t, Term *in, Term *out, unsigned depth) {
    if (depth > PL_LEFT_NESTING) {
        pl_error(p, "resource_error", "goal_depth", NULL);
        return NULL;
    }
    Term *whole = NULL, **rest = &whole;
    for (;; t = arg(t, 1)) {
        Grammar form = pl_tag(t) == FUNCTOR ? grammar(pl_name(t), pl_arity(t)) : APPLY;
        if (form != SEQUENCE && form != ALTERNATIVE)
            break;
        Term *after = form == SEQUENCE ? variable(p) : out;
        Term *left = expand(p, arg(t, 0), in, after, depth + 1);
        if (!left)
            return NULL;
        *rest = binary(p, form == SEQUENCE ? pl_name(t) : ";", left, left);
        rest = pl_arg_slot(*rest, 1);
        if (form == SEQUENCE)
            in = after;
    }
    *rest = expand_part(p, t, in, out, depth);
    return *rest ? whole : NULL;
}

/* Head, Pushback --> Body becomes a clause. Head, Guard ==> Body becomes a
 * rule with =>, and there only a list is a pushback. */
Term *pl_expand_dcg(Pl *p, Term *rule) {
    bool matches = has(rule, "==>", 2);
    Term *in = variable(p), *out = variable(p);
    Term *head = arg(rule, 0), *push = NULL, *guard = NULL;
    if (has(head, ",", 2)) {
        push = arg(head, 1);
        head = arg(head, 0);
        if (matches && !pl_is_cell(p, push) && !pl_is_nil(p, push)) {
            guard = push;
            push = NULL;
        }
    }
    if (pl_tag(head) == VARIABLE) {
        pl_instantiation(p);
        return NULL;
    }
    head = extend(p, head, in, out);
    if (!head)
        return NULL;
    Term *rest = push ? variable(p) : out;
    Term *body = expand(p, arg(rule, 1), in, rest, 0);
    if (push && body) {
        Term *back = expand(p, push, out, rest, 0);
        body = back ? binary(p, ",", body, back) : NULL;
    }
    if (!body)
        return NULL;
    if (guard)
        head = binary(p, ",", head, guard);
    return binary(p, matches ? "=>" : ":-", head, body);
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

Term *pl_phrase_goal(Pl *p, Term *t) {
    Term *grammar = arg(t, 0), *in = arg(t, 1);
    Term *out = pl_arity(t) == 3 ? arg(t, 2) : nil(p);
    Name module = NULL;
    Term *plain = pl_strip_module(p, grammar, &module);
    if (!plain)
        return NULL;
    if (pl_tag(plain) == VARIABLE) {
        pl_instantiation(p);
        return NULL;
    }
    Term *lists[] = {in, out};
    for (unsigned i = 0; i < 2; ++i)
        if (pl_tag(lists[i]) != VARIABLE && !pl_is_nil(p, lists[i]) && !pl_is_cell(p, lists[i])) {
            pl_type(p, "list", lists[i]);
            return NULL;
        }
    Term *target = expand(p, grammar, in, out, 0);
    return target ? pl_goal_term(p, target) : NULL;
}
