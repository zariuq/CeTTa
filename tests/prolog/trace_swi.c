/* Test-only observation of calls made by the embedded provider.
 * Record predicate indicators, never arguments or query results. */
#include <SWI-Prolog.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

qid_t __real_PL_open_query(module_t, int, predicate_t, term_t);
bool __real_PL_call_predicate(module_t, int, predicate_t, term_t);
bool __real_PL_call(term_t, module_t);

static void trace(atom_t name, size_t arity) {
    char *bytes;
    size_t len;
    if (!PL_atom_mbchars(name, &len, &bytes, REP_UTF8 | BUF_MALLOC) || len != strlen(bytes) ||
        strpbrk(bytes, "\r\n\t"))
        abort();
    fprintf(stderr, "[swipl] %s/%zu\n", bytes, arity);
    PL_free(bytes);
}

static void trace_goal(term_t goal) {
    atom_t name;
    size_t arity;
    if (!goal || !PL_get_name_arity(goal, &name, &arity)) {
        fputs("[swipl] <unresolved>\n", stderr);
        return;
    }
    const char *s = PL_atom_chars(name);
    if (arity == 2 && s && !strcmp(s, "callPredicate")) {
        term_t value = PL_new_term_ref();
        if (!value || !PL_get_arg(1, goal, value))
            abort();
        if (PL_get_name_arity(value, &name, &arity))
            trace(name, arity);
        else
            fputs("[swipl] <unresolved>\n", stderr);
        PL_reset_term_refs(value);
    } else {
        trace(name, arity);
    }
}

static void trace_predicate(predicate_t pred, term_t args) {
    atom_t name;
    size_t arity;
    module_t owner;
    if (!PL_predicate_info(pred, &name, &arity, &owner))
        abort();
    const char *s = PL_atom_chars(name);
    if (args && s &&
        ((arity == 1 && !strcmp(s, "call")) || (arity == 2 && !strcmp(s, "callPredicate"))))
        trace_goal(args);
    else
        trace(name, arity);
}

qid_t __wrap_PL_open_query(module_t m, int flags, predicate_t p, term_t args) {
    trace_predicate(p, args);
    return __real_PL_open_query(m, flags, p, args);
}

bool __wrap_PL_call_predicate(module_t m, int flags, predicate_t p, term_t args) {
    trace_predicate(p, args);
    return __real_PL_call_predicate(m, flags, p, args);
}

bool __wrap_PL_call(term_t t, module_t m) {
    trace_goal(t);
    return __real_PL_call(t, m);
}
