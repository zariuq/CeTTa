#include "answer_projection.h"

/* A constructor context is injective in each field. Inside an immutable
 * search the ground result demanded by a surrounding let can therefore
 * travel down its last pending field. This is a shape restriction, never
 * a substitution: actual bindings still come from the ordinary let. */
static Atom *relay_wanted(TmMachine *m, TmContinuation *k) {
    if (!k || !m->query.relay || (!m->retain_reads && !m->direct_demand) || m->space != m->home ||
        m->program->mixed.in_term_binders) return NULL;
    if (k->kind == K_ARGUMENT) return k->expected;
    return k->kind == K_BIND && k->code->local && !atom_has_vars(k->code->pattern)
        ? k->code->pattern : NULL;
}

typedef enum { RELAY_PRODUCER, RELAY_CONSTRUCTOR, RELAY_OBSERVATION } RelayShapeRole;

static bool relay_shape_head(TmMachine *m, TmBranch *branch, TmCode *c, RelayShapeRole role) {
    if (!c->head || !c->arity || c->op != TM_CALL || c->home || c->contextual) return false;
    Atom *name = c->head->source;
    if (!relay_equation_head(name, c->arity) || tm_named(name, "ABTBind") ||
        tm_named(name, "NativeHandle") || registry_lookup_ref(m->registry, name)) return false;
    if (role == RELAY_OBSERVATION) {
        if (!relay_undeclared_head(m->program, name) ||
            cetta_relay_word_interpreted(&m->program->binders, atom_symbol_current_id(name), c->arity))
            return false;
    } else if (!relay_plain_head(m->program, name, c->arity)) return false;
    size_t i, end;
    tm_equation_range(m->program, SYMBOL_ID_NONE, &i, &end);
    if (i != end) return false;
    if (role != RELAY_PRODUCER) {
        tm_equation_range(m->program, atom_symbol_current_id(name), &i, &end);
        if (i != end) return false;
    }
    /* Record the negative registry read as a dependency of the cut. */
    if (!m->retain_reads) return true;
    Atom *read = value(m, branch, name);
    return read && atom_eq(name, read);
}

static bool relay_same_form(const Atom *wanted, const TmCode *c) {
    return wanted->kind == ATOM_EXPR && wanted->expr.len == c->arity + 1u &&
        atom_eq(wanted->expr.elems[0], c->head->source);
}

static bool relay_variable_fields(const TmCode *code) {
    for (uint32_t i = 0; i < code->arity; ++i)
        if (code->children[i]->source->kind != ATOM_VAR) return false;
    return true;
}

static bool relay_projection_name(void *scope, Atom *field) {
    TmMachine *m = scope;
    if (field->kind == ATOM_VAR) return true;
    if (!relay_equation_head(field, 0) || !relay_plain_head(m->program, field, 0) ||
        cetta_relay_word_has_meaning(&m->program->binders, atom_symbol_current_id(field)) ||
        registry_lookup_ref(m->registry, field)) return false;
    size_t i, end;
    tm_equation_range(m->program, atom_symbol_current_id(field), &i, &end);
    return i == end;
}

/* A direct question needs neither a retained-search grant nor a new
 * evaluator. Limit it to one open call, a ground result and a passive
 * observation. No active sibling or answer handler may edit the theory.
 * The recursive family is checked separately before any pruning. */
static bool relay_direct_question(TmMachine *m, TmBranch *branch) {
    TmCode *root = branch->code;
    if (!root || root->op != TM_LET || !root->local || atom_has_vars(root->pattern)) return false;
    TmCode *call = root->children[2 - root->binding], *result = root->children[2];
    return relay_shape_head(m, branch, call, RELAY_PRODUCER) && relay_variable_fields(call) &&
        (result->source->kind != ATOM_EXPR || relay_shape_head(m, branch, result, RELAY_OBSERVATION)) &&
        cetta_answer_projection(result->source, m, relay_projection_name);
}

/* This fragment is closed under the recursive call. Each equation
 * returns a variable or a constructor with variable fields and at most
 * one final recursive call on variables. No evaluation, check, capture
 * or residual observation can be skipped inside a rejected arm. */
static bool relay_result_clash(TmMachine *m, TmBranch *b, TmCode *body, Atom *call) {
    Atom *wanted = relay_wanted(m, b->continuation);
    if (!wanted || !body->head || !body->arity || body->op != TM_CALL ||
        body->head->source->kind != ATOM_SYMBOL || relay_same_form(wanted, body) ||
        b->bindings.eq_len || b->bindings.prime_ext || call->kind != ATOM_EXPR ||
        atom_may_be_contextual(call) || atom_structural_may_have_internal_tag(call) ||
        !relay_shape_head(m, b, b->code, RELAY_PRODUCER) ||
        !relay_shape_head(m, b, body, RELAY_CONSTRUCTOR)) return false;
    Atom *head = b->code->head->source;
    if (!atom_eq(head, call->expr.elems[0])) return false;
    size_t i, end;
    tm_equation_range(m->program, atom_symbol_current_id(head), &i, &end);
    for (; i < end; ++i) {
        const TmEquation *e = m->program->equations[m->program->by_head[i].ordinal];
        TmCode *rhs = e->body;
        if (!e->local || e->home || atom_may_be_contextual(e->left)) return false;
        if (rhs->source->kind == ATOM_VAR) continue;
        if (!relay_shape_head(m, b, rhs, RELAY_CONSTRUCTOR)) return false;
        for (uint32_t j = 0; j < rhs->arity; ++j) {
            TmCode *field = rhs->children[j];
            if (field->source->kind == ATOM_VAR) continue;
            if (j + 1 != rhs->arity || !relay_shape_head(m, b, field, RELAY_PRODUCER) ||
                !atom_eq(field->head->source, head) || field->arity != b->code->arity) return false;
            if (!relay_variable_fields(field)) return false;
        }
    }
    return true;
}
