#include "internal.h"

static const PlSignature predicates[] = {{"subsumes_term", 2},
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
/* SWI reflection enumerates visible procedures. Keep the executable
 * signatures as the source for both lookup and variable-arity queries. */
void pl_signature_rows(Pl *p, Rows *rows, Term *indicator, const PlSignature *table, size_t len) {
    Term *name = pl_tag(indicator) == VARIABLE ? NULL : arg(indicator, 0);
    Term *arity = name ? arg(indicator, 1) : NULL;
    for (size_t i = 0; i < len; i++) {
        PlSignature sig = table[i];
        if ((name && is_atom(name) && strcmp(pl_name(name), sig.name)) ||
            (arity && pl_tag(arity) == INTEGER && pl_i64(arity) != sig.arity))
            continue;
        Pred *pred = pl_pred(p, intern(p, sig.name), sig.arity, false);
        if (!pred || !pred->defined)
            pl_add_row(p, rows, pl_indicator(p, sig.name, sig.arity), NULL, NULL);
    }
}
void pl_builtin_rows(Pl *p, Rows *rows, Term *indicator) {
    pl_signature_rows(p, rows, indicator, predicates, sizeof(predicates) / sizeof(*predicates));
    pl_swi_rows(p, rows, indicator);
}
Pred *pl_by_indicator(Pl *p, Term *x, bool create) {
    Name module = NULL;
    if (pl_swi(p) && !(x = pl_strip_module(p, x, &module)))
        return NULL;
    unsigned extra = pl_swi(p) && has(x, "//", 2) ? 2 : 0;
    if (!extra && !has(x, "/", 2)) {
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
    if (pl_i64(n) > PL_MAX_ARITY - extra) {
        pl_error(p, "representation_error", "max_arity", NULL);
        return NULL;
    }
    unsigned arity = (unsigned)pl_i64(n) + extra;
    if (pl_protected(p, pl_name(name), arity)) {
        pl_permission(p, "modify", "static_procedure", x);
        return NULL;
    }
    /* A declaration defines the predicate in its module. */
    return create ? pl_definition(p, module, pl_name(name), arity)
                  : pl_pred_in(p, module, pl_name(name), arity, false);
}
typedef struct {
    Cursor cursor;
    uint64_t epoch;
} ClauseRetry;

static bool inspect(Pl *p, Goal *g, Term *head, Term *body, Cursor cursor, bool retract) {
    ClauseRetry state = g->op == RETRY_BUILTIN ? *(ClauseRetry *)g->retry.data
                                               : (ClauseRetry){cursor, p->clauses->epoch};
    Clause *c = pl_take(&state.cursor);
    if (!c)
        return false;
    if (state.cursor.exact || state.cursor.wild) {
        ClauseRetry *more = g->op == RETRY_BUILTIN ? g->retry.data : pl_raw(p->heap, sizeof(*more));
        *more = state;
        pl_retry(p, g, 0, more);
    }
    Term **slots;
    PL_OBSERVE(p, PL_SEEN_CELL_HEAD);
    if (!pl_match_head(p, c, head, &slots) || !unify(p, body, pl_instance(p, c->body, slots)))
        return false;
    Term *call = deref(g->term);
    if (has(call, "clause", 3) && !unify(p, arg(call, 2), pl_reference(p, c)))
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
bool pl_inspect(Pl *p, Goal *g, Term *head, Term *body, Cursor cursor) {
    return inspect(p, g, head, body, cursor, false);
}
Pred *pl_clause_access(Pl *p, Name module, Name name, unsigned arity, bool retract) {
    Pred *pred = pl_pred_in(p, module, name, arity, false);
    /* With no definition the name may be a built-in. Its clauses are
     * private. Only a protected one is a static procedure to retract from. */
    bool builtin = !(pred && pred->defined) &&
                   (retract ? pl_protected(p, name, arity) : pl_reserved(p, name, arity));
    if (builtin || (pred && pred->protected) ||
        (pred && pred->defined && !pred->dynamic && (retract || !pl_swi(p)))) {
        pl_permission(p, retract ? "modify" : "access",
                      retract ? "static_procedure" : "private_procedure",
                      pred ? pl_owner_indicator(p, pred) : pl_indicator(p, name, arity));
        return NULL;
    }
    return pred;
}
static bool clauses(Pl *p, Goal *g, Name module, Term *head, Term *body, bool retract) {
    if (pl_swi(p) && !(head = pl_strip_module(p, head, &module)))
        return false;
    /* A retry already owns its predicate and generation, even if a
     * later definition of the same name is no longer accessible. */
    if (g->op == RETRY_BUILTIN)
        return inspect(p, g, head, body, (Cursor){0}, retract);
    if (!retract && pl_tag(head) == PL_NULLARY)
        head = pl_named(p, pl_name(head), 0);
    if (!pl_callable(head))
        return pl_type(p, "callable", head);
    Pred *pred = pl_clause_access(p, module, pl_name(head), pl_arity(head), retract);
    if (!pred)
        return false;
    /* retract/1 matches a stored head as data. A nullary goal was
     * normalized to its atom on assertion, so f() cannot match it. */
    if (retract && pl_tag(head) == PL_NULLARY)
        return false;
    return inspect(p, g, head, body, pl_cursor(p, pred, head), retract);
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
/* The type tests of ISO 8.3 and callable/1. Their evaluation and the
 * term operations both use this table. The signature table above lists
 * the same names again, as built-in predicates. */
typedef enum {
    TEST_VAR,
    TEST_NONVAR,
    TEST_INTEGER,
    TEST_FLOAT,
    TEST_NUMBER,
    TEST_ATOM,
    TEST_ATOMIC,
    TEST_COMPOUND,
    TEST_CALLABLE,
    TEST_NONE
} TypeTest;
static const char *const type_tests[TEST_NONE] = {
    [TEST_VAR] = "var",       [TEST_NONVAR] = "nonvar", [TEST_INTEGER] = "integer",
    [TEST_FLOAT] = "float",   [TEST_NUMBER] = "number", [TEST_ATOM] = "atom",
    [TEST_ATOMIC] = "atomic", [TEST_COMPOUND] = "compound", [TEST_CALLABLE] = "callable"};
static TypeTest type_test(Name name) {
    for (TypeTest i = 0; i < TEST_NONE; i++)
        if (*type_tests[i] == *name && !strcmp(type_tests[i], name))
            return i;
    return TEST_NONE;
}
bool pl_type_test_name(Name name) {
    return type_test(name) != TEST_NONE;
}
int pl_type_test(Name name, Tag tag, bool compound) {
    compound |= tag == PL_NULLARY;
    switch (type_test(name)) {
    case TEST_VAR: return tag == VARIABLE;
    case TEST_NONVAR: return tag != VARIABLE;
    case TEST_INTEGER: return tag == INTEGER || tag == PL_BIGINT;
    case TEST_FLOAT: return tag == REAL;
    case TEST_NUMBER: return tag == REAL || tag == INTEGER || tag == PL_BIGINT;
    case TEST_ATOM: return tag == FUNCTOR && !compound;
    case TEST_ATOMIC: return !compound && tag != VARIABLE;
    case TEST_COMPOUND: return compound;
    case TEST_CALLABLE: return tag == FUNCTOR || tag == PL_NULLARY;
    case TEST_NONE: break;
    }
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
        PL_OBSERVE(p, PL_SEEN_FIRST_COMMIT);
        p->run.todo = pl_goal(p, pl_opcode(p, a), a, cut, g->handler, p->run.depth);
        return true;
    }
    if (pl_assertion(p, pl_name(t), pl_arity(t))) {
        if (b && pl_tag(b) != VARIABLE)
            return pl_uninstantiation(p, b);
        /* Allocate before publication, but bind afterwards. The
         * reference variable can occur in the asserted template. */
        Term *ref = b ? pl_reference(p, NULL) : NULL;
        if (!pl_add(p, a, !strcmp(pl_name(t), "asserta"), PL_ASSERT))
            return false;
        if (!b)
            return true;
        pl_reference_published(p, ref);
        return unify(p, b, ref);
    }
    if (pl_swi(p)) {
        if (has(t, "erase", 1)) {
            Clause *cl = pl_dereference(p, a);
            if (!cl)
                return false;
            if (!cl->owner->dynamic)
                return pl_permission(p, "modify", "static_procedure",
                                     pl_owner_indicator(p, cl->owner));
            pl_retire(p, cl, ++p->generation);
            return true;
        }
        if (has(t, "clause", 3) && pl_tag(c) != VARIABLE) {
            Clause *cl = pl_dereference(p, c);
            if (!cl)
                return false;
            Term **slots = cl->slots ? pl_raw(p->heap, cl->slots * sizeof(*slots)) : NULL;
            for (unsigned i = 0; i < cl->slots; ++i)
                slots[i] = variable(p);
            Term *head = pl_instance(p, cl->head, slots);
            if ((cl->owner->module && pl_tag(a) == VARIABLE) || has(a, ":", 2))
                head =
                    binary(p, ":", atom(p, cl->owner->module ? cl->owner->module : "user"), head);
            return unify(p, a, head) && unify(p, b, pl_instance(p, cl->body, slots));
        }
    }
    if (has(t, "clause", 2) || (pl_swi(p) && has(t, "clause", 3))) {
        if (!pl_callable(a))
            return pl_type(p, "callable", a);
        /* The body argument is a pattern. Only assertion converts it
         * into an executable goal. */
        if (pl_tag(b) != VARIABLE && !pl_callable(b))
            return pl_type(p, "callable", b);
        return clauses(p, g, NULL, a, b, false);
    }
    if (has(t, "retract", 1)) {
        Name module = NULL;
        if (pl_swi(p) && !(a = pl_strip_module(p, a, &module)))
            return false;
        bool rule = has(a, ":-", 2);
        return clauses(p, g, module, rule ? arg(a, 0) : a,
                       rule ? arg(a, 1) : p->fact.term, true);
    }
    if (has(t, "retractall", 1)) {
        if (!pl_callable(a))
            return pl_type(p, "callable", a);
        Name module = NULL;
        if (pl_swi(p) && !(a = pl_strip_module(p, a, &module)))
            return false;
        if (!pl_callable(a))
            return pl_type(p, "callable", a);
        if (pl_tag(a) == PL_NULLARY)
            a = pl_named(p, pl_name(a), 0);
        Pred *pred = pl_writable_predicate(p, module, pl_name(a), pl_arity(a));
        if (!pred)
            return false;
        pred->defined = true;
        pl_dynamic(p, pred);
        Cursor cur = pl_cursor(p, pred, a);
        Clause *cl;
        while ((cl = pl_take(&cur))) {
            Mark saved = mark(p);
            PL_OBSERVE(p, PL_SEEN_CELL_HEAD);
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
            return pl_permission(p, "modify", "static_procedure", pl_owner_indicator(p, pred));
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
