#include "internal.h"

static const struct {
    Name name;
    unsigned arity;
} predicates[] = {{"subsumes_term", 2},
                  {"term_variables", 2},
                  {"arg", 3},
                  {"functor", 3},
                  {"=..", 2},
                  {"sort", 2},
                  {"keysort", 2},
                  {"false", 0},
                  {"call", 2},
                  {"call", 3},
                  {"call", 4},
                  {"call", 5},
                  {"call", 6},
                  {"call", 7},
                  {"call", 8},
                  {"is", 2},
                  {"=:=", 2},
                  {"=\\=", 2},
                  {"<", 2},
                  {"=<", 2},
                  {">", 2},
                  {">=", 2},
                  {"atom_length", 2},
                  {"atom_concat", 3},
                  {"sub_atom", 5},
                  {"atom_chars", 2},
                  {"atom_codes", 2},
                  {"char_code", 2},
                  {"number_chars", 2},
                  {"number_codes", 2},
                  {"current_prolog_flag", 2},
                  {"set_prolog_flag", 2},
                  {"current_predicate", 1},
                  {"retractall", 1},
                  {"current_op", 3},
                  {"char_conversion", 2},
                  {"current_char_conversion", 2},
                  {"open", 3},
                  {"open", 4},
                  {"close", 1},
                  {"close", 2},
                  {"stream_property", 2},
                  {"set_stream_position", 2},
                  {"current_input", 1},
                  {"current_output", 1},
                  {"set_input", 1},
                  {"set_output", 1},
                  {"nl", 1},
                  {"at_end_of_stream", 0},
                  {"at_end_of_stream", 1},
                  {"flush_output", 0},
                  {"flush_output", 1},
                  {"get_char", 1},
                  {"get_char", 2},
                  {"get_byte", 1},
                  {"get_byte", 2},
                  {"get_code", 1},
                  {"get_code", 2},
                  {"peek_char", 1},
                  {"peek_char", 2},
                  {"peek_byte", 1},
                  {"peek_byte", 2},
                  {"peek_code", 1},
                  {"peek_code", 2},
                  {"put_char", 1},
                  {"put_char", 2},
                  {"put_byte", 1},
                  {"put_byte", 2},
                  {"put_code", 1},
                  {"put_code", 2},
                  {"read", 1},
                  {"read", 2},
                  {"write", 2},
                  {"writeq", 2},
                  {"write_canonical", 2},
                  {"read_term", 2},
                  {"read_term", 3},
                  {"write_term", 2},
                  {"write_term", 3},
                  {"true", 0},
                  {"fail", 0},
                  {"!", 0},
                  {",", 2},
                  {";", 2},
                  {"->", 2},
                  {"call", 1},
                  {"\\+", 1},
                  {"catch", 3},
                  {"throw", 1},
                  {"repeat", 0},
                  {"once", 1},
                  {"findall", 3},
                  {"bagof", 3},
                  {"setof", 3},
                  {"=", 2},
                  {"\\=", 2},
                  {"unify_with_occurs_check", 2},
                  {"==", 2},
                  {"\\==", 2},
                  {"@<", 2},
                  {"@=<", 2},
                  {"@>", 2},
                  {"@>=", 2},
                  {"compare", 3},
                  {"var", 1},
                  {"nonvar", 1},
                  {"atom", 1},
                  {"atomic", 1},
                  {"compound", 1},
                  {"number", 1},
                  {"integer", 1},
                  {"float", 1},
                  {"acyclic_term", 1},
                  {"ground", 1},
                  {"callable", 1},
                  {"copy_term", 2},
                  {"halt", 0},
                  {"halt", 1},
                  {"asserta", 1},
                  {"assertz", 1},
                  {"retract", 1},
                  {"abolish", 1},
                  {"clause", 2},
                  {"write", 1},
                  {"writeq", 1},
                  {"write_canonical", 1},
                  {"nl", 0},
                  {"op", 3}};
bool pl_known(Name name, unsigned arity) {
    for (size_t i = 0; i < sizeof(predicates) / sizeof(*predicates); i++)
        if (predicates[i].arity == arity && !strcmp(predicates[i].name, name))
            return true;
    return false;
}
Pred *pl_by_indicator(Pl *p, Term *x, bool create) {
    if (!has(x, "/", 2)) {
        pl_type(p, "predicate_indicator", x);
        return NULL;
    }
    Term *name = arg(x, 0), *n = arg(x, 1);
    if (!is_atom(name)) {
        pl_type(p, "atom", name);
        return NULL;
    }
    if (pl_tag(n) != INTEGER) {
        pl_type(p, "integer", n);
        return NULL;
    }
    if (pl_i64(n) < 0) {
        pl_domain(p, "not_less_than_zero", n);
        return NULL;
    }
    if (pl_i64(n) > PL_MAX_ARITY) {
        pl_error(p, "representation_error", "max_arity", NULL);
        return NULL;
    }
    if (pl_known(pl_name(name), (unsigned)pl_i64(n))) {
        pl_permission(p, "modify", "static_procedure", x);
        return NULL;
    }
    return pl_pred(p, pl_name(name), (unsigned)pl_i64(n), create);
}
typedef struct {
    Cursor cursor;
    uint64_t epoch;
} ClauseRetry;

static bool clauses(Pl *p, Goal *g, Term *head, Term *body, bool retract) {
    if (pl_tag(head) != FUNCTOR)
        return pl_type(p, "callable", head);
    Pred *pred = pl_pred(p, pl_name(head), pl_arity(head), false);
    if ((pred ? pred->reserved : pl_known(pl_name(head), pl_arity(head))) ||
        (pred && pred->defined && !pred->dynamic))
        return pl_permission(p, retract ? "modify" : "access",
                             retract ? "static_procedure" : "private_procedure",
                             pl_indicator(p, pl_name(head), pl_arity(head)));
    if (!pred)
        return false;
    ClauseRetry state = g->op == RETRY_BUILTIN
                            ? *(ClauseRetry *)g->retry.data
                            : (ClauseRetry){pl_cursor(p, pred, head), p->clauses->epoch};
    Clause *c = pl_take(&state.cursor);
    if (!c)
        return false;
    if (state.cursor.exact || state.cursor.wild) {
        ClauseRetry *more = g->op == RETRY_BUILTIN ? g->retry.data : pl_raw(p->heap, sizeof(*more));
        *more = state;
        pl_retry(p, g, 0, more);
    }
    Term **slots;
    if (!pl_match_head(p, c, head, &slots) || !unify(p, body, pl_instance(p, c->code->term, slots)))
        return false;
    if (retract && c->died == UINT64_MAX) {
        /* A retry reports the old match but erases only that occurrence
         * in the live predicate, never a later identical assertion. */
        if (state.epoch != p->clauses->epoch)
            c = pl_live(p, c->born);
        if (c)
            pl_retire(p, c, ++p->generation);
    }
    return true;
}
static bool check_operator(Pl *p, int priority, Name spec, Term *x) {
    if (!is_atom(x))
        return pl_type(p, "atom", x);
    if (!strcmp(pl_name(x), ","))
        return pl_permission(p, "modify", "operator", x);
    if (!strcmp(pl_name(x), "[]") || !strcmp(pl_name(x), "{}") ||
        (!strcmp(pl_name(x), "|") && (strlen(spec) != 3 || (priority > 0 && priority <= 1000))))
        return pl_permission(p, "create", "operator", x);
    if (priority && spec[0] != 'f')
        for (Operator *o = p->ops; o; o = o->next)
            if (o->priority && o->name == pl_name(x) && o->spec[0] != 'f' &&
                strlen(o->spec) != strlen(spec))
                return pl_permission(p, "create", "operator", x);
    return true;
}
int pl_type_test(Name name, Tag tag, bool compound) {
    if (!strcmp(name, "var"))
        return tag == VARIABLE;
    if (!strcmp(name, "nonvar"))
        return tag != VARIABLE;
    if (!strcmp(name, "integer"))
        return tag == INTEGER;
    if (!strcmp(name, "float"))
        return tag == REAL;
    if (!strcmp(name, "number"))
        return tag == REAL || tag == INTEGER;
    if (!strcmp(name, "atom"))
        return tag == FUNCTOR && !compound;
    if (!strcmp(name, "atomic"))
        return !compound && tag != VARIABLE;
    if (!strcmp(name, "compound"))
        return compound;
    if (!strcmp(name, "callable"))
        return tag == FUNCTOR;
    return -1;
}

bool pl_builtin(Pl *p, Goal *g, bool *found) {
    Term *t = deref(g->term);
    Term *a = pl_arity(t) ? arg(t, 0) : NULL, *b = pl_arity(t) > 1 ? arg(t, 1) : NULL,
         *c = pl_arity(t) > 2 ? arg(t, 2) : NULL;
    *found = true;
    if (pl_arity(t) == 1) {
        int result = pl_type_test(pl_name(t), pl_tag(a), pl_arity(a) != 0);
        if (result >= 0)
            return result;
    }
    if (has(t, "acyclic_term", 1))
        return pl_acyclic(p, a);
    if (has(t, "@<", 2))
        return pl_compare(p, a, b) < 0;
    if (has(t, "@=<", 2))
        return pl_compare(p, a, b) <= 0;
    if (has(t, "@>", 2))
        return pl_compare(p, a, b) > 0;
    if (has(t, "@>=", 2))
        return pl_compare(p, a, b) >= 0;
    if (has(t, "repeat", 0)) {
        pl_choice(p, g);
        return true;
    }
    if (has(t, "once", 1)) {
        a = pl_goal_term(p, a);
        if (!a)
            return false;
        Goal *cut = pl_goal(p, COMMIT, NULL, g->next, g->handler, p->run.depth);
        p->run.todo = pl_goal(p, pl_opcode(a), a, cut, g->handler, p->run.depth);
        return true;
    }
    if (has(t, "asserta", 1) || has(t, "assertz", 1))
        return pl_add(p, a, has(t, "asserta", 1), true);
    if (has(t, "clause", 2)) {
        if (pl_tag(a) != FUNCTOR)
            return pl_type(p, "callable", a);
        /* The body argument is a pattern. Only assertion converts it
         * into an executable goal. */
        if (pl_tag(b) != VARIABLE && pl_tag(b) != FUNCTOR)
            return pl_type(p, "callable", b);
        return clauses(p, g, a, b, false);
    }
    if (has(t, "retract", 1)) {
        if (has(a, ":-", 2))
            return clauses(p, g, arg(a, 0), arg(a, 1), true);
        return clauses(p, g, a, p->fact.term, true);
    }
    if (has(t, "retractall", 1)) {
        if (pl_tag(a) != FUNCTOR)
            return pl_type(p, "callable", a);
        Pred *pred = pl_pred(p, pl_name(a), pl_arity(a), true);
        if (pred->reserved || (pred->defined && !pred->dynamic))
            return pl_permission(p, "modify", "static_procedure",
                                 pl_indicator(p, pl_name(a), pl_arity(a)));
        pred->defined = true;
        pl_dynamic(p, pred);
        Cursor cur = pl_cursor(p, pred, a);
        Clause *cl;
        while ((cl = pl_take(&cur))) {
            Mark saved = mark(p);
            if (pl_match_head(p, cl, a, NULL))
                pl_retire(p, cl, ++p->generation);
            pl_reset(p, saved);
        }
        return true;
    }
    if (has(t, "abolish", 1)) {
        Pred *pred = pl_by_indicator(p, a, false);
        if (!pred)
            return !p->error;
        if (pred->defined && !pred->dynamic)
            return pl_permission(p, "modify", "static_procedure", a);
        pl_abolish(p, pred);
        return true;
    }
    if (has(t, "op", 3)) {
        if (pl_tag(a) != INTEGER)
            return pl_type(p, "integer", a);
        if (pl_i64(a) < 0 || pl_i64(a) > 1200)
            return pl_domain(p, "operator_priority", a);
        if (!is_atom(b))
            return pl_type(p, "atom", b);
        if (!pl_spec(pl_name(b)))
            return pl_domain(p, "operator_specifier", b);
        Term **names = &c;
        size_t len = 1;
        if (!is_atom(c) && !pl_items(p, c, false, &names, &len))
            return false;
        for (size_t i = 0; i < len; i++)
            if (!check_operator(p, pl_i64(a), pl_name(b), names[i]))
                return false;
        for (size_t i = 0; i < len; i++)
            pl_op(p, pl_i64(a), pl_name(b), pl_name(names[i]));
        return true;
    }
    if (has(t, "halt", 0) || has(t, "halt", 1)) {
        if (a && pl_tag(a) != INTEGER)
            return pl_type(p, "integer", a);
        p->exit_code = a ? (int)pl_i64(a) : 0;
        p->halt = true;
        return true;
    }

    if (pl_structural(p, g, found))
        return true;
    if (*found || p->error)
        return false;
    if (pl_text(p, g, found))
        return true;
    if (*found || p->error)
        return false;
    if (pl_environment(p, g, found))
        return true;
    if (*found || p->error)
        return false;
    if (pl_io(p, g, found))
        return true;
    if (*found || p->error)
        return false;
    *found = false;
    return false;
}
