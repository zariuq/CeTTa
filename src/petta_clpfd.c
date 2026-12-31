#include "petta_clpfd.h"

#include <string.h>

Atom *petta_clpfd_compound(Arena *arena, const char *name, Atom *a, Atom *b) {
    Atom *head = atom_symbol(arena, name);
    Atom *body = b ? atom_expr3(arena, head, a, b) : atom_expr2(arena, head, a);
    return body ? atom_petta_prolog_compound(arena, body) : NULL;
}

static const char *head_name(SymbolId head) {
    const char *name = head == SYMBOL_ID_NONE ? NULL : symbol_bytes(g_symbols, head);
    return name && name[0] == '#' ? name : NULL;
}

bool petta_clpfd_function(SymbolId head, const char **op) {
    static const char *const functions[] = {"#+", "#-", "#*", "#div", "#//", "#mod", "#min", "#max"};
    const char *name = head_name(head);
    for (size_t k = 0; name && k < sizeof(functions) / sizeof(functions[0]); k++) {
        if (strcmp(name, functions[k]) == 0) {
            if (op)
                *op = functions[k] + 1;
            return true;
        }
    }
    return false;
}

bool petta_clpfd_reified(SymbolId head, CettaRelation *relation) {
    const char *name = head_name(head);
    CettaRelation found;
    if (!name || !cetta_law_relation(name, &found) || found == CETTA_UP_TO || found == CETTA_FROM)
        return false;
    if (relation)
        *relation = found;
    return true;
}

/* The body (name arg...) of a compound: in its carrier, or as written. */
static Atom *body_of(Atom *atom) {
    Atom *body = NULL;
    if (atom_petta_prolog_compound_body(atom, &body) || atom_prolog_compound_body(atom, &body))
        return body;
    return NULL;
}
/* The two arguments of NAME(A, B), whatever the name is, without clpfd: in
 * front of it. */
static const char *two_places(Atom *goal, Atom **a, Atom **b) {
    for (;;) {
        Atom *body = body_of(goal);
        body = body ? body : goal;
        if (!body || body->kind != ATOM_EXPR || body->expr.len != 3u || body->expr.elems[0]->kind != ATOM_SYMBOL)
            return NULL;
        *a = body->expr.elems[1];
        *b = body->expr.elems[2];
        const char *name = symbol_bytes(g_symbols, atom_symbol_current_id(body->expr.elems[0]));
        if (!name || strcmp(name, ":") != 0 || !atom_is_symbol(*a, "clpfd"))
            return name;
        goal = *b;
    }
}
bool petta_clpfd_relation_goal(Atom *goal, CettaRelation *relation, Atom **left, Atom **right) {
    const char *name = two_places(goal, left, right);
    return name && cetta_law_relation(name, relation);
}
bool petta_clpfd_is_constraint(Atom *goal) {
    Atom *a, *b;
    CettaRelation relation;
    const char *name = two_places(goal, &a, &b);
    return name && (cetta_law_relation(name, &relation) || strcmp(name, "in") == 0);
}

/* ---- PeTTa's terms for the laws ---- */

static Atom *open_term(void *context, Atom *atom) {
    (void)context;
    CettaEnd value;
    return atom->kind == ATOM_VAR || atom->kind == ATOM_SYMBOL || cetta_end_read(atom, &value) ? atom : body_of(atom);
}
static Atom *fresh_variable(void *context) {
    const PettaClpfdTurn *turn = context;
    return turn->fresh(turn->context);
}
static Atom *compound(void *context, const char *name, Atom *const *args, size_t n) {
    return petta_clpfd_compound(context, name, args[0], n > 1u ? args[1] : NULL);
}

CettaSettled petta_clpfd_post(const PettaClpfdTurn *turn, CettaRelation relation, Atom *left, Atom *right,
                              Atom **culprit) {
    const CettaLawTerms terms = {.context = (void *)turn, .open = open_term, .fresh = fresh_variable};
    return cetta_delay_post(turn->service, turn->mark, &terms, relation, left, right, culprit);
}
CettaSettled petta_clpfd_take(const PettaClpfdTurn *turn, Atom *goal, Atom **culprit) {
    const CettaLawTerms terms = {.open = open_term};
    CettaIntegers n = {turn->arena, false};
    CettaRelation relation;
    Atom *a, *b;
    const CettaIntegerSet *set;
    CettaEnd value;
    if (petta_clpfd_relation_goal(goal, &relation, &a, &b))
        return petta_clpfd_post(turn, relation, a, b, culprit);
    CettaReadSays says = cetta_set_read(&n, &terms, b, &set, culprit);
    if (says)
        return says == CETTA_READ_NO_MEMORY ? CETTA_NO_MEMORY : CETTA_NO_EXPRESSION;
    *culprit = a;
    if (a->kind == ATOM_VAR)
        return cetta_delay_tell(turn->service, turn->mark, a->var_id, set);
    return !cetta_end_read(a, &value) ? CETTA_NO_INTEGER : cetta_set_has(set, value) ? CETTA_SETTLED : CETTA_CONTRADICTION;
}
Atom *petta_clpfd_statement(Arena *arena, const CettaDelayService *service, const CettaDelayGoal *goal) {
    const CettaLawTerms terms = {.context = arena, .compound = compound};
    CettaIntegers n = {arena, false};
    Atom *says = cetta_delay_statement(service, goal, &n, &terms);
    return n.failed ? NULL : says;
}
Atom *petta_clpfd_error(Arena *arena, CettaSettled said, Atom *culprit) {
    Atom *formal = said == CETTA_NO_EXPRESSION
                       ? petta_clpfd_compound(arena, "domain_error", atom_symbol(arena, "clpfd_expression"), culprit)
                   : said == CETTA_NO_INTEGER
                       ? petta_clpfd_compound(arena, "type_error", atom_symbol(arena, "integer"), culprit)
                   : said == CETTA_NO_MEMORY
                       ? petta_clpfd_compound(arena, "resource_error", atom_symbol(arena, "memory"), NULL) : NULL;
    return formal ? atom_error(arena, formal, atom_var_with_id(arena, "_", fresh_var_id())) : NULL;
}
