#include "internal.h"

/* A grammar consumes the difference between two lists. Translate the
 * source rule once and let phrase/3 use the same expansion for a body
 * supplied at run time. In particular cuts belong to the grammar rule.
 * ISO/IEC TS 13211-3 and SWI-Prolog expand alike. Where they do not,
 * the profile decides. */
static Term *extend(Pl *p, Term *term, Term *in, Term *out) {
    if (!pl_callable(term)) {
        pl_type(p, "callable", term);
        return NULL;
    }
    Term *args[] = {in, out};
    Term *result = pl_extend_arguments(p->heap, term, args, 2);
    if (!result)
        pl_too_wide(p);
    return result;
}

typedef enum { APPLY, EMPTY_ACTION, ACTION, LOOKAHEAD, SEQUENCE, ALTERNATIVE, QUALIFY } Grammar;
/* ISO has no {}//0, *->//2 and (:)//2. They are nonterminals there. */
static Grammar grammar(const Pl *p, Name name, unsigned arity) {
    if (arity == 0) {
        if (!strcmp(name, "!")) return ACTION;
        if (pl_swi(p) && !strcmp(name, "{}")) return EMPTY_ACTION;
    } else if (arity == 1) {
        if (!strcmp(name, "{}")) return ACTION;
        if (!strcmp(name, "\\+")) return LOOKAHEAD;
    } else if (arity == 2) {
        if (!strcmp(name, ",") || !strcmp(name, "->")) return SEQUENCE;
        if (!strcmp(name, ";") || !strcmp(name, "|")) return ALTERNATIVE;
        if (pl_swi(p) && !strcmp(name, "*->")) return SEQUENCE;
        if (pl_swi(p) && !strcmp(name, ":")) return QUALIFY;
    }
    return APPLY;
}
static Grammar construct(const Pl *p, const Term *t) {
    return pl_tag(t) == FUNCTOR ? grammar(p, pl_name(t), pl_arity(t)) : APPLY;
}
bool pl_nonterminal(Pl *p, Name name, unsigned arity) {
    return !(arity == 2 && name == p->list_cons) && !(!arity && name == p->list_nil) &&
           grammar(p, name, arity) == APPLY;
}

static Term *phrase(Pl *p, Term *body, Term *in, Term *out) {
    Term *call = functor(p, "phrase", 3);
    *pl_arg_slot(call, 0) = body;
    *pl_arg_slot(call, 1) = in;
    *pl_arg_slot(call, 2) = out;
    return call;
}
static Term *inside(Pl *p, Term *module, Term *goal) {
    return module ? binary(p, ":", module, goal) : goal;
}
/* Nothing is consumed. The two write the equation in opposite directions. */
static Term *unchanged(Pl *p, Term *in, Term *out) {
    return pl_swi(p) ? binary(p, "=", out, in) : binary(p, "=", in, out);
}
/* The list T stands between IN and OUT. ISO waits for the end of an open
 * list. SWI-Prolog says that it is no list. */
static Term *terminals(Pl *p, Term *t, Term *in, Term *out) {
    size_t n;
    Term *tail = pl_list_tail(t, &n, pl_swi(p)), *list = out, **end = &list;
    bool open = tail && pl_tag(tail) == VARIABLE;
    if (!tail || (open && pl_swi(p))) {
        pl_type(p, "list", t);
        return NULL;
    }
    if (open) {
        pl_instantiation(p);
        return NULL;
    }
    for (; n; --n, t = arg(t, 1)) {
        *end = cons(p, arg(t, 0), out);
        end = pl_arg_slot(*end, 1);
    }
    return binary(p, "=", in, list);
}
/* A part of a body that is still to be translated, and the place of its goal. MODULE qualifies each
 * goal in it, up to the next qualifier. ENTRY is a list that is read elsewhere, too: by the other
 * branches of an alternative around the part, or by the caller of phrase/2,3. Only an equation in the
 * goal can make it one with OUT. */
typedef struct {
    Term *body, *module, *in, *out;
    const Term *entry;
    Term **goal;
    PlRound round; /* the way from the whole body to this part */
    bool test;     /* what is on the list above it belongs to \+ BODY */
} Part;
typedef struct {
    Part *items;
    size_t count, room;
} Parts;
static void put_part(Parts *parts, Part part) {
    PUSH_TEMP(parts->items, parts->count, parts->room, part);
}
/* The goal of a part, which can have places for the goals of its own parts. */
static Term *expand_part(Pl *p, Parts *parts, Part part) {
    Term *t = part.body, *in = part.in, *out = part.out, *later = atom(p, "true");
    Grammar form = construct(p, t);
    if (form == SEQUENCE || form == ALTERNATIVE || form == QUALIFY) {
        if (pl_comes_back(&part.round, t)) {
            pl_error(p, "representation_error", "cyclic_term", NULL);
            return NULL;
        }
        Part left = part, right = part;
        left.body = arg(t, 0);
        right.body = arg(t, 1);
        if (form == QUALIFY) {
            right.module = left.body;
            put_part(parts, right);
            return later;
        }
        Term *goal = binary(p, form == SEQUENCE ? pl_name(t) : ";", later, later);
        left.goal = pl_arg_slot(goal, 0);
        right.goal = pl_arg_slot(goal, 1);
        if (form == SEQUENCE) {
            left.out = right.in = variable(p);
            left.entry = NULL;
        } else
            left.entry = right.entry = in;
        put_part(parts, right);
        put_part(parts, left);
        return goal;
    }
    if (pl_tag(t) == VARIABLE)
        return phrase(p, inside(p, part.module, t), in, out);
    if (pl_tag(t) == PL_TEXT_STRING)
        t = pl_chars(p, pl_string_spelling(p, t), true);
    if (pl_is_nil(p, t) || pl_is_cell(p, t))
        return terminals(p, t, in, out);
    if (form == EMPTY_ACTION) {
        if (part.entry && deref(in) == deref((Term *)part.entry))
            return binary(p, ",", later, unchanged(p, in, out));
        return unify(p, out, in) ? later : NULL;
    }
    if (form == ACTION)
        return binary(p, ",", pl_arity(t) ? inside(p, part.module, arg(t, 0)) : t,
                      unchanged(p, in, out));
    if (form == LOOKAHEAD) {
        Term *test = unary(p, "\\+", later);
        part.body = arg(t, 0);
        part.out = variable(p);
        part.entry = NULL;
        part.goal = pl_arg_slot(test, 0);
        part.test = !pl_swi(p);
        if (part.test)
            put_part(parts, part);
        part.test = false;
        put_part(parts, part);
        return binary(p, ",", test, unchanged(p, in, out));
    }
    Term *goal = extend(p, t, in, out);
    return goal ? inside(p, part.module, goal) : NULL;
}
static Term *expand(Pl *p, Term *t, Term *in, Term *out, const Term *entry) {
    Term *whole = NULL;
    Parts parts = {0};
    put_part(&parts, (Part){.body = t, .in = in, .out = out, .entry = entry, .goal = &whole});
    while (parts.count) {
        Part part = parts.items[--parts.count];
        if (part.test || (*part.goal = expand_part(p, &parts, part)))
            continue;
        while (parts.count && !parts.items[parts.count - 1].test)
            --parts.count;
        if (!parts.count) {
            whole = NULL;
            break;
        }
        /* In ISO this is \+ phrase(Body,S0,_). What is wrong with the
         * body shows when the test runs. */
        part = parts.items[--parts.count];
        p->error = NULL;
        *part.goal = phrase(p, part.body, part.in, part.out);
    }
    pl_drop(parts.items);
    return whole;
}

/* A rule cannot define a construct of grammars. */
static bool definable(Pl *p, Term *head) {
    if (pl_tag(head) == VARIABLE)
        return pl_instantiation(p);
    if (!pl_callable(head) || pl_nonterminal(p, pl_name(head), pl_arity(head)))
        return true;
    if (pl_swi(p))
        return pl_permission(p, "define", "dcg_nonterminal", head);
    Term *indicator = binary(p, "//", atom(p, pl_name(head)), integer(p, pl_arity(head)));
    return pl_permission(p, "modify", "static_procedure", indicator);
}
/* Head, Pushback --> Body becomes a clause. Head, Guard ==> Body becomes a
 * rule with =>, and there only a list is a pushback. In ISO it is always one. */
Term *pl_expand_dcg(Pl *p, Term *rule) {
    bool swi = pl_swi(p), matches = has(rule, "==>", 2);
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
    Name module = NULL;
    bool qualified = swi && has(head, ":", 2);
    if (qualified && !(head = pl_strip_module(p, head, &module)))
        return NULL;
    if (!definable(p, head) || !(head = extend(p, head, in, out)))
        return NULL;
    if (qualified)
        head = binary(p, ":", atom(p, module ? module : "user"), head);
    Term *rest = push ? variable(p) : out;
    Term *body = expand(p, arg(rule, 1), in, rest, NULL);
    if (push && body) {
        Term *back = swi ? expand(p, push, out, rest, NULL) : terminals(p, push, out, rest);
        body = back ? binary(p, ",", body, back) : NULL;
    }
    if (!body)
        return NULL;
    if (guard)
        head = binary(p, ",", head, guard);
    return binary(p, matches ? "=>" : ":-", head, body);
}

/* What phrase/2,3 call. It keeps nothing but the goal, so a binding of its lists
 * would be lost. SWI-Prolog calls a body that is the atom {} like any other name. */
static Term *whole_body(Pl *p, Term *body, Term *in, Term *out) {
    PlRound round = {0};
    Term *plain = body, *module = NULL;
    for (; construct(p, plain) == QUALIFY && !pl_comes_back(&round, plain); plain = arg(plain, 1))
        module = arg(plain, 0);
    return construct(p, plain) == EMPTY_ACTION ? inside(p, module, extend(p, plain, in, out))
                                               : expand(p, body, in, out, in);
}
bool pl_expand_phrase(Pl *p, Term *call, Term *result) {
    if (pl_tag(call) != FUNCTOR || !pl_phrase_call(p, pl_name(call), pl_arity(call)))
        return false;
    Term *grammar = arg(call, 0);
    if (pl_tag(grammar) == VARIABLE)
        return false;
    Term *out = pl_arity(call) == 3 ? arg(call, 2) : nil(p);
    Term *body = whole_body(p, grammar, arg(call, 1), out);
    return body && unify(p, result, body);
}

Term *pl_phrase_goal(Pl *p, Term *t) {
    bool swi = pl_swi(p);
    Term *grammar = arg(t, 0), *in = arg(t, 1);
    Term *out = pl_arity(t) == 3 ? arg(t, 2) : nil(p);
    Name module = NULL;
    Term *plain = swi ? pl_strip_module(p, grammar, &module) : grammar;
    if (!plain)
        return NULL;
    if (pl_tag(plain) == VARIABLE) {
        pl_instantiation(p);
        return NULL;
    }
    /* Whether the lists are checked is up to the system in ISO. SWI-Prolog
     * looks at their first cells. The iso profile takes any term. */
    Term *lists[] = {in, out};
    for (unsigned i = 0; swi && i < 2; ++i)
        if (pl_tag(lists[i]) != VARIABLE && !pl_is_nil(p, lists[i]) && !pl_is_cell(p, lists[i])) {
            pl_type(p, "list", lists[i]);
            return NULL;
        }
    Term *target = whole_body(p, grammar, in, out);
    return target ? pl_goal_term(p, target) : NULL;
}
