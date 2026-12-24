/* A sort without arguments is written "S" or ("S"). The form of a sort has
 * every such sort written as its name. The view of a sort through a pattern
 * is the instance of the pattern in which every open variable stands for
 * the applied spelling, or for the symbol alone where the solver of
 * judgments reads it. All are compared with their definition on random
 * sorts whose parts are shared, so that the trees are far too large to walk. */
#include "tcalc_derivation.h"
#include "tcalc_formation.h"
#include "tcalc_syntax.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { FAMILIES = 24, SIZE = 120, LEAVES = 12 };

/* One sort in several spellings, and a pattern with the instances that are
 * this sort, for a variable of the calculus and for one of the solver. */
typedef struct { TcTerm form, applied, solved, other, pattern, instance, reading; } Sort;

typedef struct { TcTerms *terms; uint64_t random; Sort sort[SIZE]; uint32_t variables; } Making;

static uint32_t choose(Making *m, uint32_t count) {
    m->random ^= m->random << 13;
    m->random ^= m->random >> 7;
    m->random ^= m->random << 17;
    return (uint32_t)((m->random >> 11) % count);
}

static TcTerm word(TcTerms *terms, const char *text) { return tc_symbol(terms, text, strlen(text)); }

static TcTerm form(TcTerms *terms, uint32_t count, TcTerm a, TcTerm b, TcTerm c) {
    const TcTerm items[] = {a, b, c};
    TcTerm made = tc_expression(terms, items, count);
    assert(made);
    return made;
}

/* A quarter of the patterns are variables. The value of a variable can
 * stand in a term as well, so it is applied throughout. */
static TcTerm open_somewhere(Making *m, Sort *made) {
    if (choose(m, 4)) return made->pattern;
    TcTerm variable = choose(m, 2) ? tc_local(m->terms, m->variables++) : tc_unknown(m->terms, m->variables++);
    assert(variable);
    made->instance = made->applied;
    made->reading = made->solved;
    return variable;
}

/* A name in both spellings, or a term with an index that is no sort. */
static Sort leaf(Making *m, uint32_t number) {
    TcTerms *terms = m->terms;
    char text[16];
    (void)snprintf(text, sizeof text, "S%u", number);
    TcTerm name = number % 2 ? word(terms, text) : tc_string(terms, text, strlen(text));
    TcTerm alone = form(terms, 1, name, 0, 0);
    Sort made = {.form = name, .applied = alone, .solved = number % 2 ? name : alone,
                 .other = choose(m, 2) ? name : alone, .pattern = choose(m, 2) ? name : alone};
    if (number >= LEAVES - 4) {
        TcTerm index = number % 2 ? name : alone, zero = tc_integer(terms, 0);
        if (number == LEAVES - 1) index = tc_binding_form(terms, TC_BINDER_INDEX, &zero, 1);
        TcTerm family = form(terms, 2, word(terms, "At"), index, 0);
        made = (Sort){family, family, family, family, family, 0, 0};
    }
    made.instance = made.reading = made.pattern;
    made.pattern = open_somewhere(m, &made);
    return made;
}

static TcTerm former(TcTerms *terms, uint32_t kind, TcTerm domain, TcTerm body) {
    static const char *const single[] = {"HashBag", "HashSet", "Vec", "Multi", "result"};
    if (kind < 5) return form(terms, 2, word(terms, single[kind]), body, 0);
    if (kind == 5) return form(terms, 3, word(terms, "Arrow"), domain, body);
    body = tc_binding_form(terms, TC_BINDER_LAMBDA, &body, 1);
    return form(terms, 3, word(terms, "Pi"), domain, body);
}

static TcTerm spelling(Making *m, const Sort *sort) {
    const TcTerm all[] = {sort->form, sort->applied, sort->other, sort->instance};
    return all[choose(m, 4)];
}

static Sort composed(Making *m, uint32_t count) {
    TcTerms *terms = m->terms;
    /* Recent parts, so that the sorts become deep. */
    uint32_t recent = count < 8 ? count : 8, kind = choose(m, 7);
    const Sort *domain = &m->sort[count - 1 - choose(m, recent)], *body = &m->sort[count - 1 - choose(m, recent)];
    Sort made = {
        .form = former(terms, kind, domain->form, body->form),
        .applied = former(terms, kind, domain->applied, body->applied),
        .solved = former(terms, kind, domain->solved, body->solved),
        .other = former(terms, kind, spelling(m, domain), spelling(m, body)),
        .pattern = former(terms, kind, domain->pattern, body->pattern),
        .instance = former(terms, kind, domain->instance, body->instance),
        .reading = former(terms, kind, domain->reading, body->reading),
    };
    made.pattern = open_somewhere(m, &made);
    return made;
}

static void check_sort(Making *m, const Sort *sort, const Sort *another) {
    TcTerms *terms = m->terms;
    TcTerm variable = tc_local(terms, 0), free = word(terms, "Free"), at = word(terms, "At");
    const TcTerm all[] = {sort->form, sort->applied, sort->other, sort->instance};
    for (uint32_t i = 0; i < 4; ++i) {
        assert(tc_sort_form(terms, all[i]) == sort->form);
        assert(tc_sort_view(terms, all[i], variable, TC_NULLARY_APPLIED) == sort->applied);
        assert(tc_sort_view(terms, all[i], variable, TC_NULLARY_SOLVED) == sort->solved);
        assert(tc_sort_view(terms, all[i], sort->pattern, TC_NULLARY_APPLIED) == sort->instance);
        assert(tc_sort_view(terms, all[i], sort->pattern, TC_NULLARY_SOLVED) == sort->reading);
        /* A closed pattern of the same sort is the view. Of another sort it says nothing. */
        TcNullaryValue value = i % 2 ? TC_NULLARY_SOLVED : TC_NULLARY_APPLIED;
        assert(tc_sort_view(terms, all[i], sort->other, value) == sort->other);
        assert(tc_same_sort(terms, all[i], another->other) == (sort->form == another->form));
        if (sort->form != another->form)
            assert(tc_sort_view(terms, all[i], another->other, value) == sort->form);
        /* The tag of a name with one field, and of a collection of any size. */
        TcTerm name = form(terms, 2, free, all[i], 0), bag = former(terms, 0, 0, all[i]);
        TcTerm open_name = form(terms, 2, free, sort->pattern, 0);
        assert(tc_tagged_head(terms, name, 2, 0) == form(terms, 2, free, sort->form, 0));
        assert(tc_tagged_head(terms, name, 2, open_name) == form(terms, 2, free, sort->instance, 0));
        assert(tc_tagged_head(terms, bag, 5, 0) == former(terms, 0, 0, sort->form));
        TcTerm open_bag = former(terms, 0, 0, sort->pattern);
        assert(tc_tagged_head(terms, bag, 5, open_bag) == former(terms, 0, 0, sort->instance));
        /* Other forms keep what they have. */
        TcTerm index = form(terms, 2, at, all[i], 0);
        assert(tc_tagged_head(terms, name, 3, 0) == name && tc_tagged_head(terms, index, 2, 0) == index);
        assert(tc_sort_form(terms, index) == index);
    }
}

/* A part that occurs twice has the instance of its own pattern each time,
 * also after a part that is too large to be written as a tree. */
static void check_two_patterns(TcTerms *terms, const Sort *large, const Sort *sort) {
    TcTerm variable = tc_local(terms, 0);
    TcTerm twice = former(terms, 5, sort->form, sort->form), open = former(terms, 5, sort->pattern, variable);
    TcTerm value = former(terms, 5, sort->instance, sort->applied);
    assert(tc_sort_view(terms, former(terms, 5, large->form, twice), former(terms, 5, large->pattern, open),
                        TC_NULLARY_APPLIED) == former(terms, 5, large->instance, value));
}

/* The sorts of a step are one sort for both ends, or a pair. */
static void check_ends(TcTerms *terms, const Sort *source, const Sort *target) {
    TcTerm sorts = word(terms, "sorts"), view = 0;
    bool one = source->form == target->form;
    TcTerm open_pair = form(terms, 3, sorts, source->pattern, target->pattern);
    TcTerm formed = one ? source->form : form(terms, 3, sorts, source->form, target->form);
    const TcTerm written[] = {form(terms, 3, sorts, source->other, target->other), formed};
    for (uint32_t i = 0; i < 2; ++i) {
        assert(tc_endpoint_form(terms, written[i]) == formed);
        assert(tc_endpoint_view(terms, written[i], open_pair, TC_NULLARY_APPLIED, &view) == TC_DECIDED_ADMITTED);
        assert(view == form(terms, 3, sorts, source->instance, target->instance));
        /* A single place has no instance for two different sorts. */
        TcDecision single = tc_endpoint_view(terms, written[i], source->pattern, TC_NULLARY_APPLIED, &view);
        assert(single == (one ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED) && (!one || view == source->instance));
    }
}

/* A telescope or a function sort gives a sort with the value of a parameter
 * put in. The value is a term, here ("S"), and the sort is in form. */
static void check_instances(void) {
    static const char text[] =
        "(native-binder lam)\n"
        "(result-sort \"S\" \"Sort\")\n"
        "(result-sort \"a\" \"S\")\n"
        "(telescope \"run\" (Pi \"Sort\" (A. (Pi (Arrow A A) (f. (Pi A (x. (result (HashBag A)))))))))\n";
    TcTerms *terms = tc_terms_new();
    TcSyntaxError error;
    TcDeclarations declarations;
    TcProgram *program = terms ? tc_read_program(terms, text, strlen(text), &declarations, &error) : NULL;
    assert(program);
    ProgramView view = tc_program_view(program);
    TcTerm name = tc_string(terms, "S", 1), sort = form(terms, 1, name, 0, 0), a = tc_string(terms, "a", 1);
    TcTerm member = form(terms, 1, a, 0, 0), arrow = former(terms, 5, name, name), bag = former(terms, 0, 0, name);
    TcTerm identity = tc_integer(terms, 0);
    identity = tc_binding_form(terms, TC_BINDER_INDEX, &identity, 1);
    identity = tc_binding_form(terms, TC_BINDER_LAMBDA, &identity, 1);
    const TcTerm items[] = {tc_string(terms, "run", 3), sort, identity, member};
    TcTerm value = tc_expression(terms, items, 4), given = 0, domain, range;
    const TcConstructor *run = tc_constructor(&view, items[0]);
    assert(value && run);
    const TcTerm expected[] = {arrow, name, bag};
    uint64_t remaining = 1000;
    for (uint32_t port = 1; port <= 3; ++port)
        assert(tc_constructor_type_at(terms, run, value, port, &given, &remaining) == TC_DECIDED_ADMITTED &&
               given == expected[port - 1]);
    assert(tc_formation_sort(terms, &view, value, NULL, 0, &remaining) == bag);
    assert(tc_telescope_domain(terms, run->type, items + 1, 1, &given, &remaining) == TC_DECIDED_ADMITTED && given == arrow);
    TcBinder *binder = NULL;
    TcTerm index = tc_integer(terms, 0);
    index = tc_binding_form(terms, TC_BINDER_INDEX, &index, 1);
    TcTerm dependent = former(terms, 6, tc_string(terms, "Sort", 4), former(terms, 5, index, index));
    assert(tc_function_scope(terms, &binder, dependent, sort, &domain, &range, &remaining) == TC_DECIDED_ADMITTED &&
           range == arrow);
    tc_binder_free(binder);
    tc_judgments_free(declarations.judgments);
    tc_program_free(program);
    tc_terms_free(terms);
}

int main(void) {
    check_instances();
    for (uint64_t family = 1; family <= FAMILIES; ++family) {
        Making m = {.terms = tc_terms_new(), .random = family * UINT64_C(0x9e3779b97f4a7c15)};
        assert(m.terms);
        for (uint32_t i = 0; i < SIZE; ++i) {
            m.sort[i] = i < LEAVES ? leaf(&m, i) : composed(&m, i);
            const Sort *another = &m.sort[choose(&m, i + 1)];
            check_sort(&m, &m.sort[i], another);
            check_ends(m.terms, &m.sort[i], another);
            check_ends(m.terms, another, another);
        }
        for (uint32_t i = LEAVES; i < SIZE; ++i) check_two_patterns(m.terms, &m.sort[SIZE - 1], &m.sort[i]);
        tc_terms_free(m.terms);
    }
    printf("PASS: the forms and views of %d random sorts agree with their definition\n", FAMILIES * SIZE);
    return 0;
}
