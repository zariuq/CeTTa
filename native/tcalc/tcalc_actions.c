/* Active terms are ordinary rules with one extra dependency. The
 * lexical opening is shared with the term language. Occurrence choices,
 * checks, substitutions and publication belong to the rule engine. */
#include "tcalc_actions.h"
#include "tcalc_binder.h"
#include "tcalc_records.h"
#include "tcalc_scoped.h"

#include <stdlib.h>
#include <string.h>

static uint32_t width(const TcTerms *t, TcTerm term) {
    return tc_kind(t, term) == TC_EXPRESSION ? tc_length(t, term) : 0;
}

bool tc_action_atom(const TcTerms *terms, TcTerm atom) {
    if (!width(terms, atom)) return false;
    TcTerm head = tc_item(terms, atom, 0);
    return head && (head == terms->await_head || head == terms->whenever_head ||
                    head == terms->scope_head || head == terms->rewrite_head ||
                    head == terms->rewrite_label);
}

/* Run a one-atom rule under a typed binder. Lift the rule as a whole,
 * before solving it. In particular a new local can depend on each
 * surrounding variable and the continuation can carry that dependency
 * to the next call. The regular matcher decides the lifted rule. */
typedef struct {
    TcTerms *terms;
    TcTerm marker, arrow;
    TcTerm *sort;
    uint32_t count;
} Surroundings;

static TcTerm wrap(const Surroundings *s, TcTerm term, bool label) {
    for (uint32_t j = s->count; term && j; --j) {
        term = tc_binding_form(s->terms, TC_BINDER_LAMBDA, &term, 1);
        if (term && label) {
            TcTerm fields[] = {s->marker, s->sort[j - 1], term};
            term = tc_expression(s->terms, fields, 3);
        }
    }
    return term;
}

static TcTerm under_sort(const Surroundings *s, TcTerm sort) {
    for (uint32_t j = s->count; sort && j; --j) {
        TcTerm fields[] = {s->arrow, s->sort[j - 1], sort};
        sort = tc_expression(s->terms, fields, 3);
    }
    return sort;
}

static TcTerm under_fields(const Surroundings *s, TcTerm list) {
    TcTerms *t = s->terms;
    uint32_t n = width(t, list);
    TcTerm *fields = calloc(n, sizeof(*fields));
    if (!fields) return 0;
    fields[0] = tc_item(t, list, 0);
    for (uint32_t j = 1; j < n; ++j) fields[j] = under_sort(s, tc_item(t, list, j));
    TcTerm result = t->failed ? 0 : tc_expression(t, fields, n);
    free(fields);
    return result;
}

/* Insert the path through the scope and the lambda at each level.
 * The check at that path will read each operand under those binders. */
static TcTerm under_contract(const Surroundings *s, TcTerm contract) {
    TcTerms *t = s->terms;
    TcTerm path = tc_item(t, contract, 1);
    uint32_t n = width(t, path);
    if (s->count > (UINT32_MAX - n) / 2) return 0;
    TcTerm *p = calloc(n + 2 * s->count, sizeof(*p));
    if (!p) return 0;
    p[0] = tc_item(t, path, 0);
    for (uint32_t j = 0; j < s->count; ++j) {
        p[1 + 2*j] = tc_integer(t, 2);
        p[2 + 2*j] = tc_integer(t, 1);
    }
    for (uint32_t j = 1; j < n; ++j) p[2*s->count + j] = tc_item(t, path, j);
    TcTerm fields[4] = {tc_item(t, contract, 0), tc_expression(t, p, n + 2*s->count)};
    free(p);
    for (uint32_t j = 2; j < 4; ++j) fields[j] = under_fields(s, tc_item(t, contract, j));
    return fields[1] && fields[2] && fields[3] ? tc_expression(t, fields, 4) : 0;
}

static bool under_rule(TcProgram *builder, const ProgramView *program, const TcStoredRule *r,
                       const Surroundings *s) {
    TcTerms *t = s->terms;
    TcTerm pattern = wrap(s, tc_scoped_raise(t, program->term[r->terms], s->count), true);
    TcTerm made = wrap(s, tc_scoped_raise(t, program->term[r->terms + 1], s->count), true);
    TcTerm contract = r->argument_sorts ? under_contract(s, r->argument_sorts) : 0;
    if (!pattern || !made || (r->argument_sorts && !contract)) return false;
    TcCheck *checks = r->check_count ? calloc(r->check_count, sizeof(*checks)) : NULL;
    if (r->check_count && !checks) return false;
    bool ok = true;
    for (uint32_t i = 0; ok && i < r->check_count; ++i) {
        const uint64_t *words = program->check + 4*((size_t)r->checks + i);
        TcCheck *c = &checks[i];
        c->kind = (TcCheckKind)words[0];
        c->left = wrap(s, tc_scoped_raise(t, (TcTerm)words[1], s->count), false);
        c->right = c->kind == TC_CHECK_FORMED ? under_sort(s, (TcTerm)words[2]) :
                   wrap(s, tc_scoped_raise(t, (TcTerm)words[2], s->count), false);
        ok = c->left && c->right;
    }
    TcRule rule = {.name = program->name + r->name, .locals = r->locals,
                   .take = &pattern, .takes = 1, .make = &made, .makes = 1,
                   .argument_sorts = contract, .check = checks, .checks = r->check_count};
    /* Appending a raised rule may relocate the very prefix it came from. */
    TcSpelling products = r->products;
    size_t bytes = strlen(rule.name) + 1;
    char *name = malloc(bytes);
    if (name) rule.name = memcpy(name, rule.name, bytes);
    ok = ok && name && tc_program_add_rule(builder, &rule);
    free(name);
    if (ok) tc_rule_surroundings(builder, s->count, products);
    free(checks);
    return ok;
}

/* A port names a path to a call and a prefix of input fields.
 * Compare only literal constructors on those fields. A flexible head
 * or a binder operation can change shape during substitution. */
static bool incompatible_inputs(const TcTerms *t, TcTerm ports, TcTerm pattern, TcTerm subject) {
    TcTerm path = tc_item(t, ports, 1);
    for (uint32_t j = 1; j < width(t, path); ++j) {
        uint32_t i = (uint32_t)tc_value(t, tc_item(t, path, j));
        if (i >= width(t, pattern) || i >= width(t, subject)) return false;
        TcTerm head = tc_item(t, pattern, 0);
        if (tc_kind(t, head) != TC_SYMBOL || head != tc_item(t, subject, 0)) return false;
        pattern = tc_item(t, pattern, i);
        subject = tc_item(t, subject, i);
    }
    uint32_t n = width(t, tc_item(t, ports, 2));
    if (!n || width(t, pattern) < n || width(t, subject) < n) return false;
    /* A call can have a compound operator such as (return "Term").
     * Compare complete operators only if neither can change by
     * instantiation or by a binder computation. */
    TcTerm call = tc_item(t, pattern, 0), other = tc_item(t, subject, 0);
    if (call != other)
        return tc_ground(t, call) && tc_ground(t, other) &&
               !tc_has_binding(t, call) && !tc_has_binding(t, other);
    if (!tc_ground(t, call) || tc_has_binding(t, call)) return false;
    for (uint32_t i = 1; i < n; ++i) {
        TcTerm a = tc_item(t, pattern, i), b = tc_item(t, subject, i);
        if (a == b || !width(t, a) || !width(t, b)) continue;
        TcTerm l = tc_item(t, a, 0), r = tc_item(t, b, 0);
        if (l != r && tc_kind(t, l) == TC_STRING && tc_kind(t, r) == TC_STRING) return true;
    }
    return false;
}

bool tc_append_scope_rules(TcProgram *builder, const ProgramView *program, TcTerm atom) {
    TcTerms *t = tc_program_terms(builder);
    Surroundings s = {.terms = t, .marker = t->scope_head};
    TcTerm body = atom, last = 0;
    while (width(t, body) == 3 && tc_item(t, body, 0) == s.marker) {
        TcTerm lambda = tc_item(t, body, 2);
        if (!tc_ground(t, tc_item(t, body, 1)) || tc_binder_tag(t, lambda) != TC_BINDER_LAMBDA) return true;
        last = body;
        body = tc_item(t, lambda, 1);
        ++s.count;
    }
    if (!s.count) return true;
    s.sort = calloc(s.count, sizeof(*s.sort));
    s.arrow = tc_symbol(t, "Arrow", 5);
    if (!s.sort || !s.arrow) { free(s.sort); return false; }
    TcTerm term = atom;
    for (uint32_t j = 0; j < s.count; ++j) {
        s.sort[j] = tc_item(t, term, 1);
        term = tc_item(t, tc_item(t, term, 2), 1);
    }
    bool ok = true;
    ProgramView fixed = *program;
    program = &fixed;
    for (size_t i = 0; ok && i < program->rules; ++i) {
        fixed.name = builder->name;
        fixed.rule = builder->rule;
        fixed.term = builder->term;
        fixed.check = builder->check;
        const TcStoredRule *r = program->rule + i;
        if (r->same != i || r->contextual || r->takes != 1 || r->reads || r->tells || r->makes != 1 ||
            r->selects || r->assembles) continue;
        TcTerm pat = program->term[r->terms];
        if (!width(t, pat) || tc_kind(t, tc_item(t, pat, 0)) != TC_SYMBOL) continue;
        bool closes = tc_item(t, pat, 0) == s.marker;
        TcTerm target = closes ? last : body;
        if (tc_heads_disagree(t, pat, target, true)) continue;
        if (r->argument_sorts && program->object_signature && !program->equations &&
            !program->collections && !program->cancellation.outer && !program->judgments && !t->digits &&
            incompatible_inputs(t, r->argument_sorts, pat, target)) continue;
        bool pure = true;
        for (uint32_t j = 0; pure && j < r->check_count; ++j) {
            const uint64_t *words = program->check + 4*((size_t)r->checks + j);
            pure = words[0] == TC_CHECK_EQUAL || words[0] == TC_CHECK_DIFFERENT ||
                (words[0] == TC_CHECK_FORMED && tc_ground(t, (TcTerm)words[2]));
        }
        if (!pure) continue;
        Surroundings scope = s;
        if (closes) --scope.count;
        if (scope.count) ok = under_rule(builder, program, r, &scope);
    }
    free(s.sort);
    return ok && !t->failed;
}
