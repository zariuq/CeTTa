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
                                         {"number_chars", 2, PL_COMMAND},
                                         {"number_codes", 2, PL_COMMAND},
                                         {"current_prolog_flag", 2},
                                         {"set_prolog_flag", 2, PL_COMMAND},
                                         {"current_predicate", 1},
                                         {"retractall", 1},
                                         {"current_op", 3},
                                         {"char_conversion", 2, PL_COMMAND},
                                         {"current_char_conversion", 2},
                                         {"open", 3, PL_COMMAND},
                                         {"open", 4, PL_COMMAND},
                                         {"close", 1, PL_COMMAND},
                                         {"close", 2, PL_COMMAND},
                                         {"stream_property", 2, PL_ANSWERS},
                                         {"set_stream_position", 2, PL_COMMAND},
                                         {"current_input", 1, PL_COMMAND},
                                         {"current_output", 1, PL_COMMAND},
                                         {"set_input", 1, PL_COMMAND},
                                         {"set_output", 1, PL_COMMAND},
                                         {"nl", 1},
                                         {"at_end_of_stream", 0, PL_COMMAND},
                                         {"at_end_of_stream", 1, PL_COMMAND},
                                         {"flush_output", 0},
                                         {"flush_output", 1},
                                         {"get_char", 1, PL_COMMAND},
                                         {"get_char", 2, PL_COMMAND},
                                         {"get_byte", 1, PL_COMMAND},
                                         {"get_byte", 2, PL_COMMAND},
                                         {"get_code", 1, PL_COMMAND},
                                         {"get_code", 2, PL_COMMAND},
                                         {"peek_char", 1, PL_COMMAND},
                                         {"peek_char", 2, PL_COMMAND},
                                         {"peek_byte", 1, PL_COMMAND},
                                         {"peek_byte", 2, PL_COMMAND},
                                         {"peek_code", 1, PL_COMMAND},
                                         {"peek_code", 2, PL_COMMAND},
                                         {"put_char", 1},
                                         {"put_char", 2},
                                         {"put_byte", 1},
                                         {"put_byte", 2},
                                         {"put_code", 1},
                                         {"put_code", 2},
                                         {"read", 1, PL_COMMAND},
                                         {"read", 2, PL_COMMAND},
                                         {"write", 2},
                                         {"writeq", 2},
                                         {"write_canonical", 2},
                                         {"read_term", 2, PL_COMMAND},
                                         {"read_term", 3, PL_COMMAND},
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
                                         {"repeat", 0, PL_ANSWERS},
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
                                         {"halt", 0, PL_COMMAND},
                                         {"halt", 1, PL_COMMAND},
                                         {"asserta", 1},
                                         {"assertz", 1},
                                         {"retract", 1},
                                         {"abolish", 1},
                                         {"clause", 2},
                                         {"write", 1},
                                         {"writeq", 1},
                                         {"write_canonical", 1},
                                         {"nl", 0},
                                         {"op", 3, PL_COMMAND}};
static const PlSignature *signature(Name name, unsigned arity) {
    for (size_t i = 0; i < sizeof(predicates) / sizeof(*predicates); i++)
        if (predicates[i].arity == arity && !strcmp(predicates[i].name, name))
            return &predicates[i];
    return NULL;
}
bool pl_known(Name name, unsigned arity) {
    return signature(name, arity) != NULL;
}
/* Every goal that is called through a variable asks this again. NAME is
 * interned, so its address tells it from all others. The lowest byte is the
 * kind, the others are the number of the operation. */
static uint32_t command_entry(Pl *p, Name name, unsigned arity) {
    uint64_t key = (uint64_t)(uintptr_t)name << 3 | arity;
    uint32_t found = 0;
    if (arity < 8 && !cetta_u64_index_find(&p->kinds, key, &found)) {
        const PlSignature *s = signature(name, arity);
        if (!s && pl_swi(p) && (s = pl_swi_signature(name, arity)) && s->run)
            found = pl_swi_number(s) << 8;
        found |= s ? s->kind : 0;
        (void)cetta_u64_index_insert(&p->kinds, key, found);
    }
    return found;
}
PlCommand pl_command(Pl *p, Name name, unsigned arity) {
    return (PlCommand)(command_entry(p, name, arity) & 0xff);
}
PlOperation pl_operation(Pl *p, Name name, unsigned arity) {
    return pl_swi_operation(command_entry(p, name, arity) >> 8);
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
Pred *pl_clause_access(Pl *p, Name module, Name name, unsigned arity, bool retract) {
    /* Reading sees what a call in MODULE would run, inherited or not.
     * A removal only touches the module's own predicate. */
    Pred *pred = retract ? pl_pred_in(p, module, name, arity, false)
                         : pl_lookup_procedure(p, module, name, arity);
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
/* T is op(Priority, Type, Names). */
bool pl_define_operator(Pl *p, Term *t) {
    Term *a = arg(t, 0), *b = arg(t, 1), *c = pl_without_modules(p, arg(t, 2));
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
    case TEST_NUMBER: return pl_number(tag);
    case TEST_ATOM: return tag == FUNCTOR && !compound;
    case TEST_ATOMIC: return !compound && tag != VARIABLE;
    case TEST_COMPOUND: return compound;
    case TEST_CALLABLE: return tag == FUNCTOR || tag == PL_NULLARY;
    case TEST_NONE: break;
    }
    return -1;
}

/* The built-ins that read an image of their call. All others work on the
 * shared store: see selection.c and term_ops.c. */
bool pl_builtin(Pl *p, Goal *g, bool *found) {
    Term *t = deref(g->term);
    Term *a = pl_arity(t) ? arg(t, 0) : NULL;
    *found = true;
    if (has(t, "repeat", 0)) {
        pl_retry(g, 0);
        return true;
    }
    if (pl_arity(t) == 1 && pl_assertion(p, pl_name(t), 1))
        return pl_add(p, a, !strcmp(pl_name(t), "asserta"), PL_ASSERT);
    if (has(t, "abolish", 1)) {
        Pred *pred = pl_by_indicator(p, a, false);
        if (!pred)
            return !p->error;
        if (pred->defined && !pred->dynamic && (!pl_swi(p) || p->iso))
            return pl_permission(p, "modify", "static_procedure", pl_owner_indicator(p, pred));
        pl_abolish(p, pred);
        return true;
    }
    if (has(t, "op", 3))
        return pl_define_operator(p, t);
    if (has(t, "halt", 0) || has(t, "halt", 1)) {
        if (a && pl_tag(a) != INTEGER)
            return pl_type(p, "integer", a);
        p->exit_code = a ? (int)pl_i64(a) : 0;
        p->halt = true;
        return true;
    }

    bool ok = pl_structural(p, t, found);
    if (!*found)
        ok = pl_text(p, t, found);
    if (!*found)
        ok = pl_environment(p, t, found);
    return *found ? ok : pl_io(p, g, found);
}
