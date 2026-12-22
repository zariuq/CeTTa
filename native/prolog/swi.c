#include "internal.h"

/* The embedded PeTTa provider and the SWI source profile share these
 * operations independently of the optional foreign library. */
bool pl_swi_terms(Pl *p, Goal *g, bool *found) {
    Term *call = deref(g->term);
    bool successor = has(call, "succ", 2);
    if (successor || has(call, "plus", 3)) {
        *found = true;
        Term *a = arg(call, 0), *b = successor ? integer(p, 1) : arg(call, 1);
        Term *c = arg(call, pl_arity(call) - 1);
        for (unsigned i = 0; i < pl_arity(call); ++i) {
            Term *v = arg(call, i);
            if (pl_tag(v) != VARIABLE && pl_tag(v) != INTEGER && pl_tag(v) != PL_BIGINT)
                return pl_type(p, "integer", v);
            if (successor && ((pl_tag(v) == INTEGER && pl_i64(v) < 0) ||
                              (pl_tag(v) == PL_BIGINT && *pl_big_text(v) == '-')))
                return pl_domain(p, "not_less_than_zero", v);
        }
        if (successor && pl_tag(c) == INTEGER && !pl_i64(c))
            return false;
        bool left = pl_tag(a) == VARIABLE, right = pl_tag(b) == VARIABLE;
        Term *sum = left ? binary(p, "-", c, b) : right ? binary(p, "-", c, a) : binary(p, "+", a, b);
        return pl_arithmetic(p, binary(p, "is", left ? a : right ? b : c, sum), NULL);
    }
    if (has(call, "=@=", 2) || has(call, "\\=@=", 2)) {
        *found = true;
        return pl_host_variant(p, arg(call, 0), arg(call, 1)) == has(call, "=@=", 2);
    }
    if (has(call, "is_list", 1)) {
        *found = true;
        Term *tail = pl_list_tail(arg(call, 0), NULL, pl_swi(p));
        return tail && pl_is_nil(p, tail);
    }
    if (has(call, "cyclic_term", 1)) {
        *found = true;
        return !pl_acyclic(p, arg(call, 0));
    }
    return pl_host_text(p, g, found);
}

static const PlSignature builtin_paths[] = {
    {"exists_file", 1},         {"exists_directory", 1},    {"is_absolute_file_name", 1},
    {"file_directory_name", 2}, {"file_base_name", 2},      {"absolute_file_name", 2},
    {"access_file", 2},         {"file_name_extension", 3}, {"directory_file_path", 3},
    {"absolute_file_name", 3}};
static const PlSignature builtin_globals[] = {{"b_setval", 2},  {"b_getval", 2},
                                              {"nb_delete", 1},  {"nb_setarg", 3},
                                              {"nb_current", 2}, {"nb_getval", 2},
                                              {"nb_setval", 2},  {"nb_linkval", 2}};
static const PlSignature builtin_host[] = {{"get_time", 1},
                                           {"statistics", 2},
                                           {"stamp_date_time", 3},
                                           {"format_time", 3},
                                           {"read_file_to_string", 3},
                                           {"re_replace", 4}};
static const PlSignature extra[] = {
    {"atomics_to_string", 2},
    {"atomics_to_string", 3},
    {"term_size", 2},
    {"term_singletons", 2},
    {"compound_name_arguments", 3},
    {"compound_name_arity", 3},
    {"plus", 3},
    {"succ", 2},
    {"between", 3},
    {"msort", 2},
    {"not", 1},
    {"ignore", 1},
    {"assert", 1},
    {"term_to_atom", 2},
    {"fast_term_serialized", 2},
    {"fast_read", 2},
    {"fast_write", 2},
    {"term_hash", 2},
    {"numbervars", 3},
    {":", 2},
    {"format", 1},
    {"with_output_to", 2},
    {"format", 2},
    {"format", 3},
    {"flag", 3},
    {"put_attr", 3},
    {"get_attr", 3},
    {"del_attr", 2},
    {"del_attrs", 1},
    {"attvar", 1},
    {"copy_term_nat", 2},
    {"copy_term", 3},
    {"frozen", 2},
    {"garbage_collect", 0},
    {"garbage_collect_atoms", 0},
    {"current_atom", 1},
    {"current_arithmetic_function", 1},
    {"garbage_collect_clauses", 0},
    {"source_file", 2},
    {"term_attvars", 2},
    {"freeze", 2},
    {"dif", 2},
    {"$clpfd", 1},
    {"$host_service", 1},
    {"$concurrent_and", 3},
    {"$py_call", 3},
    {"$py_is_object", 1},
    {"$expand_phrase", 2},
    {"ensure_loaded", 1},
    {"load_files", 2},
    {"open_string", 2},
    {"read_string", 3},
    {"is_stream", 1},
    {"writeln", 1},
    {"writeln", 2},
    {"use_module", 1},
    {"use_module", 2},
    {"consult", 1},
    {"forall", 2},
    {"transaction", 1},
    {"transaction", 2},
    {"current_transaction", 1},
    {"snapshot", 1},
    {"with_mutex", 2},
    {"call_cleanup", 2},
    {"setup_call_cleanup", 3},
    {"setup_call_catcher_cleanup", 4},
    {"phrase", 2},
    {"phrase", 3},
    {"dynamic", 1},
    {"table", 1},
    {"untable", 1},
    {"abolish_all_tables", 0},
    {"clause", 3},
    {"clause_property", 2},
    {"asserta", 2},
    {"assertz", 2},
    {"erase", 1},
    {"predicate_property", 2},
    {"db_snapshot_scope", 2},
    {"db_snapshot_call", 2},
    {"db_snapshot_clause", 3},
    {"is_list", 1},
    {"string", 1},
    {"string_codes", 2},
    {"string_chars", 2},
    {"atom_string", 2},
    {"prolog_load_context", 2},
    {"atomic_list_concat", 2},
    {"cyclic_term", 1},
    {"*->", 2},
    {"length", 2},
    {"variant_hash", 2},
    {"=@=", 2},
    {"\\=@=", 2},
    {"string_length", 2},
    {"sub_string", 5},
    {"split_string", 4},
    {"atom_to_term", 3},
    {"atomic_list_concat", 3},
    {"must_be", 2},
    {"instantiation_error", 1},
};
/* SWI-Prolog refuses a user definition only for a predicate with its iso
 * property, which it gives to these 157 predicates in version 10.1.21,
 * including some this profile does not implement. A user file can define
 * any of its other built-in or library predicates. */
static const PlSignature iso_flagged[] = {
    {"!", 0}, {",", 2}, {"->", 2}, {";", 2}, {"<", 2}, {"=", 2}, {"=..", 2}, {"=:=", 2}, {"=<", 2},
    {"==", 2}, {"=\\=", 2}, {">", 2}, {">=", 2}, {"@<", 2}, {"@=<", 2}, {"@>", 2}, {"@>=", 2},
    {"\\+", 1}, {"\\=", 2}, {"\\==", 2}, {"abolish", 1}, {"acyclic_term", 1}, {"arg", 3},
    {"asserta", 1}, {"assertz", 1}, {"at_end_of_stream", 0}, {"at_end_of_stream", 1}, {"atom", 1},
    {"atom_chars", 2}, {"atom_codes", 2}, {"atom_concat", 3}, {"atom_length", 2}, {"atomic", 1},
    {"bagof", 3}, {"call", 1}, {"call", 2}, {"call", 3}, {"call", 4}, {"call", 5}, {"call", 6},
    {"call", 7}, {"call", 8}, {"callable", 1}, {"catch", 3}, {"char_code", 2},
    {"char_conversion", 2}, {"clause", 2}, {"close", 1}, {"close", 2}, {"compare", 3},
    {"compound", 1}, {"copy_term", 2}, {"current_char_conversion", 2}, {"current_input", 1},
    {"current_op", 3}, {"current_output", 1}, {"current_predicate", 1}, {"current_prolog_flag", 2},
    {"discontiguous", 1}, {"dynamic", 1}, {"fail", 0}, {"false", 0}, {"findall", 3}, {"float", 1},
    {"flush_output", 0}, {"flush_output", 1}, {"functor", 3}, {"get_byte", 1}, {"get_byte", 2},
    {"get_char", 1}, {"get_char", 2}, {"get_code", 1}, {"get_code", 2}, {"ground", 1}, {"halt", 0},
    {"initialization", 1}, {"integer", 1}, {"is", 2}, {"keysort", 2}, {"length", 2},
    {"message_queue_create", 2}, {"message_queue_destroy", 1}, {"message_queue_property", 2},
    {"multifile", 1}, {"mutex_create", 2}, {"mutex_destroy", 1}, {"mutex_lock", 1},
    {"mutex_property", 2}, {"mutex_trylock", 1}, {"mutex_unlock", 1}, {"nl", 0}, {"nl", 1},
    {"nonvar", 1}, {"number", 1}, {"number_chars", 2}, {"number_codes", 2}, {"numbervars", 3},
    {"once", 1}, {"op", 3}, {"open", 3}, {"open", 4}, {"peek_byte", 1}, {"peek_byte", 2},
    {"peek_char", 1}, {"peek_char", 2}, {"peek_code", 1}, {"peek_code", 2}, {"phrase", 2},
    {"phrase", 3}, {"predicate_property", 2}, {"put_byte", 1}, {"put_byte", 2}, {"put_char", 1},
    {"put_char", 2}, {"put_code", 1}, {"put_code", 2}, {"read", 1}, {"read", 2}, {"read_term", 2},
    {"read_term", 3}, {"repeat", 0}, {"retract", 1}, {"retractall", 1}, {"set_input", 1},
    {"set_output", 1}, {"set_prolog_flag", 2}, {"set_stream_position", 2}, {"setof", 3},
    {"sort", 2}, {"stream_property", 2}, {"sub_atom", 5}, {"subsumes_term", 2},
    {"term_variables", 2}, {"thread_create", 3}, {"thread_detach", 1}, {"thread_get_message", 1},
    {"thread_get_message", 2}, {"thread_get_message", 3}, {"thread_peek_message", 1},
    {"thread_peek_message", 2}, {"thread_property", 2}, {"thread_self", 1},
    {"thread_send_message", 2}, {"thread_signal", 2}, {"throw", 1}, {"true", 0},
    {"unify_with_occurs_check", 2}, {"var", 1}, {"with_mutex", 2}, {"write", 1}, {"write", 2},
    {"write_canonical", 1}, {"write_canonical", 2}, {"write_term", 2}, {"write_term", 3},
    {"writeq", 1}, {"writeq", 2}};
static bool listed(const PlSignature *table, size_t n, Name name, unsigned arity) {
    for (size_t i = 0; i < n; ++i)
        if (table[i].arity == arity && !strcmp(table[i].name, name))
            return true;
    return false;
}
#define SIGNATURES(table) table, sizeof(table) / sizeof(*(table))
bool pl_swi_iso(Name name, unsigned arity) {
    return listed(SIGNATURES(iso_flagged), name, arity);
}

/* Modules loaded from CeTTa's library directory. As SWI-Prolog's library
 * modules do, they resolve a built-in in the system module and never see
 * a user definition of its name. Other modules resolve through user. */
typedef struct PlLibraryModule {
    struct PlLibraryModule *next;
    Name name;
} LibraryModule;
bool pl_library_module(const Pl *p, Name module) {
    for (const LibraryModule *m = p->library_modules; m; m = m->next)
        if (m->name == module)
            return true;
    return false;
}
void pl_remember_library_module(Pl *p, Name module) {
    if (pl_library_module(p, module))
        return;
    LibraryModule *m = pl_alloc(&p->db, sizeof(*m));
    m->name = module;
    m->next = p->library_modules;
    p->library_modules = m;
}
static bool active_host(const Pl *p, Name name) {
    if (!strcmp(name, "read_file_to_string"))
        return p->libraries & PL_READUTIL;
    if (!strcmp(name, "re_replace"))
        return p->libraries & PL_PCRE;
    return true;
}
static bool host_op(const Pl *p, Name name, unsigned arity) {
    return listed(SIGNATURES(builtin_host), name, arity) && active_host(p, name);
}
bool pl_path_name(Name name, unsigned arity) {
    return listed(SIGNATURES(builtin_paths), name, arity);
}
/* A running goal can load another unit with these operations. */
bool pl_load_operation(Name name, unsigned arity) {
    return (arity == 1 && (!strcmp(name, "ensure_loaded") || !strcmp(name, "consult") ||
                           !strcmp(name, "use_module"))) ||
           (arity == 2 && (!strcmp(name, "use_module") || !strcmp(name, "load_files")));
}
bool pl_global_name(Name name, unsigned arity) {
    return (*name == 'n' || *name == 'b') && listed(SIGNATURES(builtin_globals), name, arity);
}
bool pl_swi_known(const Pl *p, Name name, unsigned arity) {
    return listed(SIGNATURES(extra), name, arity) || host_op(p, name, arity) ||
           pl_global_name(name, arity) || pl_path_name(name, arity) ||
           ((p->libraries & PL_READUTIL) && arity == 2 && !strcmp(name, "read_line_to_string"));
}
void pl_swi_rows(Pl *p, Rows *rows, Term *indicator) {
    pl_signature_rows(p, rows, indicator, SIGNATURES(extra));
    pl_signature_rows(p, rows, indicator, SIGNATURES(builtin_globals));
    pl_signature_rows(p, rows, indicator, SIGNATURES(builtin_paths));
    for (size_t i = 0; i < sizeof(builtin_host) / sizeof(*builtin_host); ++i)
        if (active_host(p, builtin_host[i].name))
            pl_signature_rows(p, rows, indicator, &builtin_host[i], 1);
    if (p->libraries & PL_READUTIL)
        pl_signature_rows(p, rows, indicator, &(PlSignature){"read_line_to_string", 2}, 1);
}
#undef SIGNATURES

/* The module is a coordinate of the predicate, never part of its name.
 * A qualified program clause has the same head slots as an unqualified one. */
Term *pl_strip_module(Pl *p, Term *t, Name *module) {
    for (unsigned i = 0; has(t, ":", 2); ++i) {
        if (i == 1024) {
            pl_error(p, "resource_error", "goal_depth", NULL);
            return NULL;
        }
        Term *m = arg(t, 0);
        if (!is_atom(m)) {
            pl_type(p, "atom", m);
            return NULL;
        }
        *module = has(m, "user", 0) ? NULL : pl_name(m);
        t = arg(t, 1);
    }
    return t;
}

static bool transaction_scope(Term *t) {
    return has(t, "transaction", 1) || has(t, "transaction", 2) || has(t, "snapshot", 1);
}

/* The cleanup chain already owns the live goals, innermost first.
 * The observer borrows their variables and sees the original module. */
static bool current_transaction(Pl *p, Goal *g, Name caller) {
    Rows rows = {0};
    for (Goal *m = p->run.cleanup; m; m = m->cleanup.outer) {
        if (m->op != SCOPE_FAIL || !transaction_scope(m->term))
            continue;
        Name module = NULL;
        Term *body = pl_strip_module(p, arg(m->term, 0), &module);
        if (!body)
            return false;
        if (module != caller)
            body = binary(p, ":", atom(p, module ? module : "user"), body);
        pl_add_row(p, &rows, body, NULL, NULL);
    }
    return pl_rows(p, g, rows);
}

static unsigned meta_arguments(Pl *p, Term *t) {
    if (transaction_scope(t))
        return 1;
    if (has(t, "with_mutex", 2) || has(t, "with_output_to", 2) || has(t, "freeze", 2))
        return 2;
    if (has(t, "not", 1) || has(t, "ignore", 1))
        return 1;
    if (has(t, "forall", 2))
        return 3;
    if (has(t, "call", pl_arity(t)) && pl_arity(t) > 1)
        return 1;
    return has(t, "call_cleanup", 2)                                                ? 3
           : has(t, "setup_call_cleanup", 3)                                        ? 7
           : has(t, "setup_call_catcher_cleanup", 4)                                ? 11
           : pl_branch(pl_opcode(p, t))                                             ? 3
           : has(t, "catch", 3)                                                     ? 5
           : has(t, "once", 1) || has(t, "\\+", 1) || has(t, "call", 1)             ? 1
           : pl_collects(pl_name(t), pl_arity(t)) || has(t, "db_snapshot_scope", 2) ? 2
                                                                                    : 0;
}

/* Resolve calls at the leaves of a control expression. Data arguments
 * such as X in write(X) retain their original syntax and identity. */
static Term *qualify(Pl *p, Name module, Term *t, unsigned depth);
static Term *qualify_arguments(Pl *p, Name module, Term *t, unsigned depth) {
    unsigned mask = meta_arguments(p, t);
    /* A partial application can have the same spelling and arity as
     * a protected built-in. Only its eventual arity selects a predicate. */
    bool closure = pl_arity(t) > 1 && !strcmp(pl_name(t), "call");
    bool subject = module && (pl_clause_operation(p, pl_name(t), pl_arity(t)) ||
                              pl_phrase_call(pl_name(t), pl_arity(t)) ||
                              has(t, "predicate_property", 2) || has(t, "current_predicate", 1) ||
                              has(t, "source_file", 2) || has(t, "dynamic", 1));
    if (!mask && !subject)
        return t;
    Term *result = pl_named(p, pl_name(t), pl_arity(t));
    for (unsigned i = 0; i < pl_arity(t); ++i) {
        Term *child = raw_arg(t, i);
        if (module && ((i == 0 && (closure || transaction_scope(t) || subject)) ||
                       (i == 1 && has(t, "freeze", 2))) &&
            !has(deref(child), ":", 2))
            child = binary(p, ":", atom(p, module), child);
        else if ((mask & 1u) && !(child = qualify(p, module, child, depth + 1)))
            return NULL;
        *pl_arg_slot(result, i) = child;
        mask >>= 1;
    }
    return result;
}
static Term *qualify(Pl *p, Name module, Term *t, unsigned depth) {
    if (depth > 1024) {
        pl_error(p, "resource_error", "goal_depth", NULL);
        return NULL;
    }
    if (has(t, ":", 2) || !module)
        return t;
    if (pl_tag(t) == VARIABLE)
        return binary(p, ":", atom(p, module), t);
    if (!pl_callable(t))
        return t;
    /* A definition may answer the call, so the module resolves it when it
     * runs. Compiled control and protected built-ins, which no definition
     * can replace, are fixed here with their meta arguments. A name with a
     * definition is therefore not protected. */
    Name name = pl_name(t);
    unsigned arity = pl_arity(t);
    if (pl_name_opcode(p, name, arity) == CALL) {
        Pred *pred = pl_pred_in(p, module, name, arity, false);
        if ((pred && pred->defined) || !pl_protected(p, name, arity))
            return binary(p, ":", atom(p, module), t);
    }
    return qualify_arguments(p, module, t, depth);
}
Term *pl_module_body(Pl *p, Name module, Term *body) {
    return qualify(p, module, body, 0);
}

/* Meta arguments inherit the calling module. Qualifying only the
 * selected closure slots leaves ordinary data and its aliases intact. */
bool pl_call_meta_predicate(Pl *p, Goal *g, Pred *pred, Name module, Term *t) {
    Term *head = pl_named(p, pl_name(t), pl_arity(t));
    Term *context = atom(p, module ? module : "user");
    uint64_t mask = pred->meta_arguments;
    for (unsigned i = 0; i < pl_arity(t); ++i, mask >>= 1) {
        Term *x = raw_arg(t, i);
        if ((mask & 1) && !has(deref(x), ":", 2))
            x = binary(p, ":", context, x);
        *pl_arg_slot(head, i) = x;
    }
    Goal call = {.op = CALL, .term = head, .next = g->next, .handler = g->handler, .cut = g->cut};
    if (pred->tabled)
        return pl_table_call(p, &call, pred);
    return pl_dispatch(p, &call, pl_cursor(p, pred, head), p->run.depth);
}

bool pl_qualified_call(Pl *p, Goal *g, Term *t) {
    Name module = NULL;
    Term *goal = pl_strip_module(p, t, &module);
    if (!goal)
        return false;
    if (!pl_callable(goal))
        return pl_type(p, "callable", goal);
    if (pl_tag(goal) == PL_NULLARY)
        goal = pl_named(p, pl_name(goal), 0);
    Name name = pl_name(goal);
    unsigned arity = pl_arity(goal);
    if (module) {
        Pred *pred = pl_lookup_procedure(p, module, name, arity);
        if (pred && pred->defined) {
            if (pred->meta_arguments)
                return pl_call_meta_predicate(p, g, pred, module, goal);
            /* The dispatch only borrows its input. A pending alternative
             * owns a new goal carrying the unqualified head. */
            Goal call = {
                .op = CALL, .term = goal, .next = g->next, .handler = g->handler, .cut = g->cut};
            if (pred->tabled)
                return pl_table_call(p, &call, pred);
            return pl_dispatch(p, &call, pl_cursor(p, pred, goal), p->run.depth);
        }
        if (pl_name_opcode(p, name, arity) == CALL) {
            /* Only a built-in's own meta arguments run in the module. */
            Term *call = qualify_arguments(p, module, goal, 0);
            if (!call)
                return false;
            if (has(call, "current_transaction", 1))
                return current_transaction(p, pl_goal(p, CALL, call, g->next, g->handler, g->cut),
                                           module);
            bool found;
            bool ok = pl_builtin_call(p, pl_goal(p, CALL, call, g->next, g->handler, g->cut),
                                      &found);
            if (found || p->error)
                return ok;
            if (p->autoload) {
                if (pl_auto_call(p, g, module, name, arity))
                    return true;
                if (p->error)
                    return false;
            }
            return pl_error(p, "existence_error", "procedure",
                            binary(p, ":", atom(p, module), pl_indicator(p, name, arity)));
        }
    }
    goal = pl_goal_term(p, goal);
    if (!goal || !(goal = pl_module_body(p, module, goal)))
        return false;
    p->run.todo = pl_goal(p, pl_opcode(p, goal), goal, g->next, g->handler, g->cut);
    return true;
}

static bool declare_dynamic(Pl *p, Term *indicator, unsigned depth) {
    if (depth > 1024)
        return pl_error(p, "resource_error", "goal_depth", NULL);
    if (has(indicator, ",", 2))
        return declare_dynamic(p, arg(indicator, 0), depth + 1) &&
               declare_dynamic(p, arg(indicator, 1), depth + 1);
    Pred *pred = pl_by_indicator(p, indicator, true);
    if (!pred)
        return false;
    pl_dynamic(p, pred);
    pred->defined = true;
    return true;
}

/* A source belongs to an occurrence. Assertions in the same predicate
 * have no source file. Project distinct live files for each indicator
 * before exposing the first answer, including multifile definitions. */
static bool source_files(Pl *p, Goal *g, Term *head, Term *file) {
    Term *qualifier = has(head, ":", 2) ? arg(head, 0) : NULL;
    if (qualifier)
        head = arg(head, 1);
    if (pl_tag(head) != VARIABLE && !pl_callable(head))
        return pl_type(p, "callable", head);
    Rows rows = {0};
    for (size_t i = 0; i < PL_PRED_BUCKETS; ++i) {
        for (Pred *pred = p->preds[i]; pred; pred = pred->next) {
            Name module = pred->module ? pred->module : "user";
            if ((!qualifier && pred->module) ||
                (qualifier && pl_tag(qualifier) != VARIABLE && !has(qualifier, module, 0)) ||
                (pl_tag(head) != VARIABLE &&
                 (pred->name != pl_name(head) || pred->arity != pl_arity(head))))
                continue;
            ArenaMark m = arena_mark(&p->scratch);
            PlMap seen = {0};
            for (Link *link = pred->all.first; link; link = link->next) {
                Clause *c = link->clause;
                if (!c->source || c->died != UINT64_MAX ||
                    (pl_tag(file) != VARIABLE && !has(file, c->source->file, 0)) ||
                    pl_lookup(&seen, c->source->file))
                    continue;
                pl_remember(p, &seen, c->source->file, c);
                Term *skeleton = pl_named(p, pred->name, pred->arity);
                for (unsigned j = 0; j < pred->arity; ++j)
                    *pl_arg_slot(skeleton, j) = variable(p);
                if (qualifier)
                    skeleton = binary(p, ":", atom(p, module), skeleton);
                pl_add_row(p, &rows, skeleton, atom(p, c->source->file), NULL);
            }
            arena_reset(&p->scratch, m);
        }
    }
    return pl_rows(p, g, rows);
}

static bool property(Pl *p, Goal *g, Term *head, Term *prop) {
    Name module = NULL;
    if (!(head = pl_strip_module(p, head, &module)))
        return false;
    if (!pl_callable(head))
        return pl_type(p, "callable", head);
    Pred *pred = pl_pred_in(p, module, pl_name(head), pl_arity(head), false);
    /* A user definition of a built-in's name replaces the built-in. */
    bool builtin = !(pred && pred->defined) && pl_reserved(p, pl_name(head), pl_arity(head));
    if (!builtin && !(pred && pred->defined))
        return false;
    bool dynamic = pred && pred->dynamic;
    if (has(prop, "imported_from", 1))
        return pred && pred->module && pred->module != module &&
               unify(p, arg(prop, 0), atom(p, pred->module));
    if (has(prop, "number_of_clauses", 1) && pred && !builtin) {
        Cursor cur = pl_cursor(p, pred, NULL);
        int64_t n = 0;
        while (pl_take(&cur))
            ++n;
        return unify(p, arg(prop, 0), integer(p, n));
    }
    if (pl_tag(prop) != VARIABLE) {
        return has(prop, "defined", 0) || (builtin && has(prop, "built_in", 0)) ||
               (pred && pred->tabled && has(prop, "tabled", 0)) ||
               (builtin && has(prop, "foreign", 0)) ||
               has(prop, dynamic ? "dynamic" : "static", 0) ||
               (pred && pred->multifile && has(prop, "multifile", 0));
    }
    Rows rows = {0};
    Term *t = arg(deref(g->term), 0);
    if (builtin) {
        pl_add_row(p, &rows, t, atom(p, "built_in"), NULL);
        pl_add_row(p, &rows, t, atom(p, "foreign"), NULL);
    }
    pl_add_row(p, &rows, t, atom(p, dynamic ? "dynamic" : "static"), NULL);
    if (pred && pred->multifile)
        pl_add_row(p, &rows, t, atom(p, "multifile"), NULL);
    if (pred && pred->tabled)
        pl_add_row(p, &rows, t, atom(p, "tabled"), NULL);
    pl_add_row(p, &rows, t, atom(p, "defined"), NULL);
    return pl_rows(p, g, rows);
}

/* Pin one entry link per nonempty dynamic predicate. No terms are
 * copied. On an unchanged predicate the normal postings are still
 * usable. After a write the old link and generation suffice, even
 * across an index rebuild or an assertion at the front. */
static bool enter_snapshot(Pl *p, Goal *g, Term *id, Term *body) {
    if (!pl_callable(body))
        return pl_type(p, "callable", body);
    Term *target = pl_goal_term(p, body);
    if (!target)
        return false;
    if (p->next_snapshot == INT64_MAX)
        return pl_error(p, "resource_error", "db_snapshot", NULL);
    if (!unify(p, id, integer(p, ++p->next_snapshot)))
        return false;
    size_t count = 0;
    for (size_t i = 0; i < PL_PRED_BUCKETS; ++i)
        for (Pred *pred = p->preds[i]; pred; pred = pred->next)
            count += pred->dynamic && pred->all.first;
    Snapshot *s = pl_raw(p->heap, sizeof(*s) + count * sizeof(*s->roots));
    s->generation = p->generation;
    s->outer = p->run.snapshot;
    s->id = p->next_snapshot;
    s->count = 0;
    for (size_t i = 0; i < PL_PRED_BUCKETS; ++i)
        for (Pred *pred = p->preds[i]; pred; pred = pred->next)
            if (pred->dynamic && pred->all.first) {
                s->roots[s->count].pred = pred;
                s->roots[s->count++].first = pred->all.first;
            }
    Goal *leave = pl_goal(p, LEAVE_SNAPSHOT, NULL, g->next, g->handler, g->cut);
    p->run.todo = pl_goal(p, pl_opcode(p, target), target, leave, g->handler, p->run.depth);
    p->borrowed_epoch = p->clauses->epoch;
    p->run.snapshot = s;
    s->boundary = mark(p);
    return true;
}

static bool read_snapshot(Pl *p, Goal *g, Term *id, Term *goal, Term *body) {
    Name module = NULL;
    if (!(goal = pl_strip_module(p, goal, &module)))
        return false;
    if (!pl_callable(goal))
        return pl_type(p, "callable", goal);
    Pred *pred = pl_pred_in(p, module, pl_name(goal), pl_arity(goal), false);
    if (pred && pred->defined ? !pred->dynamic : pl_reserved(p, pl_name(goal), pl_arity(goal)))
        return pl_permission(p, "access", "private_procedure",
                             pl_indicator(p, pl_name(goal), pl_arity(goal)));
    if (body && (!pred || !pred->defined))
        return false;
    if (pl_tag(id) != INTEGER)
        return pl_type(p, "db_snapshot", id);
    Snapshot *s = p->run.snapshot;
    while (s && s->id != pl_i64(id))
        s = s->outer;
    if (!s)
        return pl_error(p, "existence_error", "db_snapshot", id);
    if (!pred || !pred->defined)
        return false;
    Cursor cursor = {.generation = s->generation};
    if (pred->revision <= s->generation)
        cursor = pl_cursor(p, pred, goal);
    else
        for (size_t i = 0; i < s->count; ++i)
            if (s->roots[i].pred == pred) {
                cursor.exact = s->roots[i].first;
                break;
            }
    if (body)
        return pl_inspect(p, g, goal, body, cursor);
    Goal *call = pl_goal(p, CALL, goal, g->next, g->handler, g->cut);
    return pl_dispatch(p, call, cursor, p->run.depth);
}

/* Inspect only the list spine. Even a cyclic element counts as one.
 * An unknown tail and length leave one alternative for the next size. */
static bool list_length(Pl *p, Goal *g, Term *xs, Term *length) {
    if (pl_tag(length) == PL_BIGINT)
        return *pl_big_text(length) == '-' ? pl_domain(p, "not_less_than_zero", length)
                                           : pl_error(p, "resource_error", "stack", NULL);
    if (pl_tag(length) != VARIABLE && pl_tag(length) != INTEGER)
        return pl_type(p, "integer", length);
    if (pl_tag(length) == INTEGER && pl_i64(length) < 0)
        return pl_domain(p, "not_less_than_zero", length);
    size_t n;
    Term *tail = pl_list_tail(xs, &n, true);
    if (!tail)
        return pl_type(p, "list", xs);
    if (pl_is_nil(p, tail))
        return unify(p, length, integer(p, n));
    if (tail == length)
        return false;
    uint64_t size;
    if (pl_tag(length) == VARIABLE) {
        size = g->op == RETRY_BUILTIN ? g->retry.pos : n;
        pl_retry(p, g, size + 1, NULL);
        if (!unify(p, length, integer(p, size)))
            return false;
    } else {
        size = pl_i64(length);
        if (size < n)
            return false;
    }
    if (size - n > SIZE_MAX / (2 * sizeof(Term)))
        return pl_error(p, "resource_error", "stack", NULL);
    Term *rest, **next = &rest;
    for (; n < size; ++n) {
        *next = cons(p, variable(p), NULL);
        next = pl_arg_slot(*next, 1);
    }
    *next = nil(p);
    return unify(p, tail, rest);
}

bool pl_swi_builtin(Pl *p, Goal *g, bool *found) {
    Term *t = deref(g->term);
    Term *x = pl_arity(t) ? arg(t, 0) : NULL, *y = pl_arity(t) > 1 ? arg(t, 1) : NULL;
    *found = true;
    if (has(t, "call_cleanup", 2) || has(t, "setup_call_cleanup", 3) ||
        has(t, "setup_call_catcher_cleanup", 4))
        return pl_start_cleanup(p, g);
    if (pl_load_operation(pl_name(t), pl_arity(t)))
        return pl_load_goal(p, g, t);
    if (has(t, "$py_call", 3) || has(t, "$py_is_object", 1))
        return pl_python(p, t);
    if (has(t, "$host_service", 1)) {
        if (!pl_callable(x))
            return pl_type(p, "callable", x);
        return pl_host_builtin(p, x, PL_FILESEX | PL_RANDOM | PL_PROCESS | PL_HEAPS, found);
    }
    if (has(t, "$expand_phrase", 2))
        return pl_expand_phrase(p, x, y);
    if (has(t, "$clpfd", 1))
        return pl_constraint(p, t);
    if (has(t, "put_attr", 3) || has(t, "get_attr", 3) || has(t, "del_attr", 2) ||
        has(t, "del_attrs", 1) ||
        has(t, "attvar", 1) || has(t, "term_attvars", 2) || has(t, "frozen", 2))
        return pl_attribute(p, t);
    if (has(t, "source_file", 2))
        return source_files(p, g, x, y);
    if (has(t, "clause_property", 2))
        return pl_clause_property(p, g, x, y);
    if (has(t, "current_atom", 1))
        return pl_current_atom(p, g, x);
    if (has(t, "current_arithmetic_function", 1))
        return pl_arithmetic_functions(p, g, x);
    if (has(t, "garbage_collect_atoms", 0)) {
        pl_collect_atoms(p, g->next);
        return true;
    }
    if (has(t, "garbage_collect", 0)) {
        p->run.todo = pl_compact_tail(p, g->next, true);
        return true;
    }
    if (has(t, "garbage_collect_clauses", 0)) {
        pl_collect_clauses(p, p->borrowed_epoch);
        return true;
    }
    if (has(t, "copy_term", 3))
        return pl_copy_attributes(p, x, y, arg(t, 2));
    if (has(t, "copy_term_nat", 2))
        return unify(p, y, pl_copy(p, p->heap, x, false));
    if (has(t, "dif", 2))
        return pl_dif(p, t);
    if (has(t, "freeze", 2))
        return pl_freeze(p, g, t);
    if (has(t, "flag", 3))
        return pl_update_flag(p, t);
    if (has(t, "$concurrent_and", 3))
        return pl_work_begin(p, g);
    if (has(t, "forall", 2)) {
        /* No generated answer may fail the test. Keep both calls opaque
         * to cut and discard their bindings, including on early failure. */
        Term *counter = binary(p, ",", unary(p, "call", x), unary(p, "\\+", unary(p, "call", y)));
        p->run.todo = pl_goal(p, NEGATE, unary(p, "\\+", counter), g->next, g->handler, g->cut);
        return true;
    }
    if (has(t, "current_transaction", 1))
        return current_transaction(p, g, NULL);
    if (transaction_scope(t) ||
        has(t, "with_mutex", 2) || has(t, "with_output_to", 2)) {
        if (has(t, "with_mutex", 2) && !is_atom(x))
            return pl_type(p, "mutex", x);
        if (has(t, "transaction", 2)) {
            Term **options;
            size_t n;
            if (!pl_items(p, y, false, &options, &n))
                return false;
            for (size_t i = 0; i < n; ++i) {
                Term *opt = options[i];
                if (pl_tag(opt) == VARIABLE)
                    return pl_instantiation(p);
                if (has(opt, "bulk", 1) && !has(arg(opt, 0), "true", 0) &&
                    !has(arg(opt, 0), "false", 0))
                    return pl_type(p, "bool", arg(opt, 0));
            }
        }
        p->run.todo = pl_goal(p, SCOPE_BEGIN, t, g->next, g->handler, g->cut);
        return true;
    }
    if (pl_phrase_call(pl_name(t), pl_arity(t)))
        return pl_phrase(p, g);
    if (has(t, "dynamic", 1))
        return declare_dynamic(p, x, 0);
    if (has(t, "table", 1) || has(t, "untable", 1))
        return pl_table_declare(p, x, has(t, "table", 1));
    if (has(t, "abolish_all_tables", 0))
        return pl_tables_clear(p);
    if (has(t, "prolog_load_context", 2))
        return p->source_directory && has(x, "directory", 0) &&
               unify(p, y, atom(p, p->source_directory));
    if (pl_path_name(pl_name(t), pl_arity(t)))
        return pl_path_builtin(p, g, found);
    if (has(t, "length", 2))
        return list_length(p, g, x, y);
    if (has(t, "not", 1)) {
        p->run.todo = pl_goal(p, NEGATE, unary(p, "\\+", x), g->next, g->handler, g->cut);
        return true;
    }
    if (has(t, "ignore", 1)) {
        /* SWI-Prolog: ignore(Goal) :- Goal, !. ignore(_). */
        Term *body = binary(p, ";", binary(p, "->", unary(p, "call", x), atom(p, "true")),
                            atom(p, "true"));
        p->run.todo = pl_goal(p, pl_opcode(p, body), body, g->next, g->handler, p->run.depth);
        return true;
    }
    if (has(t, "term_size", 2))
        return unify(p, y, integer(p, pl_term_size(p, x)));
    if (has(t, "between", 3)) {
        Term *z = arg(t, 2);
        if (pl_tag(x) != INTEGER)
            return pl_type(p, "integer", x);
        bool infinite = has(y, "infinite", 0) || has(y, "inf", 0);
        if (!infinite && pl_tag(y) != INTEGER)
            return pl_type(p, "integer", y);
        int64_t lo = pl_i64(x), hi = infinite ? INT64_MAX : pl_i64(y);
        if (pl_tag(z) != VARIABLE) {
            if (pl_tag(z) != INTEGER)
                return pl_type(p, "integer", z);
            return pl_i64(z) >= lo && pl_i64(z) <= hi;
        }
        int64_t i = g->op == RETRY_BUILTIN ? (int64_t)g->retry.pos : lo;
        if (i > hi)
            return false;
        if (i < hi)
            pl_retry(p, g, (uint64_t)(i + 1), NULL);
        return unify(p, z, integer(p, i));
    }
    if (has(t, "term_singletons", 2))
        return pl_term_singletons(p, x, y);
    if (has(t, "numbervars", 3)) {
        if (pl_tag(y) != INTEGER)
            return pl_type(p, "integer", y);
        int64_t index = pl_i64(y);
        size_t n;
        Term **vars = pl_vars(p, x, NULL, &n);
        if (index > INT64_MAX - (int64_t)n) {
            pl_drop(vars);
            return pl_error(p, "representation_error", "max_integer", NULL);
        }
        bool ok = true;
        for (size_t i = 0; i < n && ok; ++i)
            ok = unify(p, vars[i], unary(p, "$VAR", integer(p, index++)));
        pl_drop(vars);
        return ok && unify(p, arg(t, 2), integer(p, index));
    }
    if (has(t, "variant_hash", 2) || has(t, "term_hash", 2)) {
        bool ground = has(t, "term_hash", 2);
        if (ground) {
            size_t n;
            pl_drop(pl_vars(p, x, NULL, &n));
            if (n)
                return true;
        }
        ArenaMark mark = arena_mark(p->heap);
        Atom *image = pl_capture_term(p, x, p->heap);
        if (!image)
            pl_exhausted();
        uint32_t hash = term_graph_variant_hash(image, p->lists, atom_hash);
        arena_reset(p->heap, mark);
        return unify(p, y, integer(p, ground ? hash & 0xffffff : hash));
    }
    if (has(t, "predicate_property", 2))
        return property(p, g, x, y);
    if (has(t, "db_snapshot_scope", 2))
        return enter_snapshot(p, g, x, y);
    if (has(t, "db_snapshot_call", 2) || has(t, "db_snapshot_clause", 3))
        return read_snapshot(p, g, x, y, pl_arity(t) == 3 ? arg(t, 2) : NULL);
    if (has(t, "instantiation_error", 1))
        return pl_instantiation(p);
    if (has(t, "must_be", 2)) {
        if (!is_atom(x))
            return pl_type(p, "atom", x);
        if (has(x, "list_or_partial_list", 0) || has(x, "list", 0))
            return pl_items(p, y, has(x, "list_or_partial_list", 0), NULL, NULL);
        int result = pl_type_test(pl_name(x), pl_tag(y), pl_arity(y) != 0);
        if (result < 0)
            return pl_error(p, "existence_error", "type", x);
        return result || pl_type(p, pl_name(x), y);
    }
    if (pl_global_name(pl_name(t), pl_arity(t)))
        return pl_global_builtin(p, t, g);
    if (host_op(p, pl_name(t), pl_arity(t)))
        return pl_host_builtin(p, t, p->libraries, found);
    return pl_swi_terms(p, g, found);
}

/* The effect of a meta-call depends on its target. A pending rule
 * publication can also change the effects of a later call. Bound the inspection of
 * control trees and visit each predicate once per closure environment.
 * Without a reporter the first reason decides. A reporter receives
 * every reachable reason with the rule path that reaches it. */
typedef struct {
    PlMutableNote note;
    void *context;
    Pred *path[PL_MUTABLE_PATH];
    unsigned depth;
} Reasons;
static bool reason(Reasons *r, const char *kind, Name name, unsigned arity) {
    if (r)
        r->note(r->context, kind, name, arity, r->path,
                r->depth < PL_MUTABLE_PATH ? r->depth : PL_MUTABLE_PATH);
    return true;
}
/* A known meta argument is a closed callable in its caller's module.
 * Its only binding in a clause is a bare formal in that argument
 * position. An application of a different closure to the same procedure
 * has to be inspected again. */
typedef struct {
    Term *term;
    Name module;
} Closure;
typedef struct Instance {
    struct Instance *previous;
    Closure args[];
} Instance;
typedef struct {
    PlMap *procedures;
    PlMap controls;
    Term *head;
    Instance *instance;
} Inspection;

/* Inspection cannot raise a goal's exception before the goal is entered.
 * An unresolved module, like an unresolved variable call, gives no
 * evidence about which operations are reachable. */
static Term *static_target(Term *t, Name *module, const Inspection *scope) {
    for (unsigned i = 0; has(t, ":", 2); ++i) {
        Term *m = raw_arg(t, 0);
        if (i == 1024 || !is_atom(m))
            return NULL;
        *module = has(m, "user", 0) ? NULL : pl_name(m);
        t = raw_arg(t, 1);
    }
    if (scope && scope->instance && pl_tag(t) == VARIABLE) {
        for (unsigned i = 0; i < pl_arity(scope->head); ++i) {
            Closure arg = scope->instance->args[i];
            if (arg.term && raw_arg(scope->head, i) == t) {
                *module = arg.module;
                return arg.term;
            }
        }
    }
    return t;
}
static bool mutable_goal(Pl *p, Term *goal, Name module, Inspection *scope, unsigned depth, Reasons *r);
static bool mutable_procedure(Pl *p, Pred *pred, Term *call, Name module, Inspection *caller,
                              unsigned depth, Reasons *r) {
    if (!pred->rules)
        return false;
    if (depth > 128)
        return reason(r, "depth", pred->name, pred->arity);
    Inspection scope = {.procedures = caller->procedures};
    if (pred->meta_arguments) {
        unsigned n = pred->arity;
        Instance *in = pl_alloc(&p->scratch, sizeof(*in) + n * sizeof(Closure));
        for (uint64_t mask = pred->meta_arguments; mask; mask &= mask - 1) {
            unsigned i = (unsigned)__builtin_ctzll(mask);
            Name context = module;
            Term *t = static_target(raw_arg(call, i), &context, caller);
            if (t && pl_callable(t) && (!pl_arity(t) || pl_template_use(t) == PL_TEMPLATE_GROUND))
                in->args[i] = (Closure){t, context};
        }
        in->previous = pl_lookup(scope.procedures, pred);
        for (Instance *earlier = in->previous; earlier; earlier = earlier->previous)
            if (!memcmp(earlier->args, in->args, n * sizeof(Closure)))
                return false;
        scope.instance = in;
        pl_remember(p, scope.procedures, pred, in);
    } else if (!pl_first_visit(p, scope.procedures, pred, NULL))
        return false;
    if (r && r->depth < PL_MUTABLE_PATH)
        r->path[r->depth] = pred;
    if (r)
        ++r->depth;
    bool found = false;
    for (Link *i = pred->all.first; i && (r || !found); i = i->next) {
        if (i->clause->died != UINT64_MAX)
            continue;
        scope.head = i->clause->head;
        /* Clause code already carries its own lexical qualifiers. */
        found |= mutable_goal(p, i->clause->code->term, NULL, &scope, depth + 1, r);
    }
    if (r)
        --r->depth;
    return found;
}
static bool mutable_goal(Pl *p, Term *goal, Name module, Inspection *scope, unsigned depth, Reasons *r) {
    if (!(goal = static_target(goal, &module, scope)))
        return reason(r, "unresolved_call", ":", 2);
    if (depth > 128 || pl_tag(goal) == VARIABLE)
        return reason(r, depth > 128 ? "depth" : "variable_goal", "_", 0);
    if (!pl_callable(goal))
        return false;
    /* A call reaches a user definition before any built-in of that name.
     * Control constructs are compiled and never reach one. */
    if (pl_name_opcode(p, pl_name(goal), pl_arity(goal)) == CALL) {
        Pred *user = pl_lookup_procedure(p, module, pl_name(goal), pl_arity(goal));
        /* A host can install an effectful rule even after a reversible
         * choice has saved this call's arguments. The effect bound of
         * the current definitions is only stable under known writers. */
        if (!p->exclusive_writer && !pl_protected(p, pl_name(goal), pl_arity(goal))) {
            Pred *local = module ? pl_pred_in(p, module, pl_name(goal), pl_arity(goal), false)
                                 : user;
            if (!local || !local->defined || local->dynamic)
                return reason(r, "rule_publication", pl_name(goal), pl_arity(goal));
        }
        if (user && user->defined)
            return mutable_procedure(p, user, goal, module, scope, depth, r);
        /* Looking inside an autoloadable file here would run ahead
         * of intervening effects. It can introduce a non-backtrackable
         * write to an object held by an older alternative. */
        if (p->autoload && !pl_reserved(p, pl_name(goal), pl_arity(goal)))
            return reason(r, "unresolved_call", pl_name(goal), pl_arity(goal));
    }
    /* A fact can affect the answers of a later call, but cannot run
     * code. A rule can mutate a compound owned by an earlier choice,
     * even if its predicate has no current declaration. */
    if (pl_assertion(p, pl_name(goal), pl_arity(goal))) {
        Term *source = static_target(raw_arg(goal, 0), &module, NULL);
        return (!source || pl_tag(source) == VARIABLE || has(source, ":-", 2)) &&
               reason(r, "rule_publication", pl_name(goal), pl_arity(goal));
    }
    if (pl_load_operation(pl_name(goal), pl_arity(goal)))
        return reason(r, "program_load", pl_name(goal), pl_arity(goal));
    if (has(goal, "dif", 2) || has(goal, "put_attr", 3) || has(goal, "$clpfd", 1) || has(goal, "freeze", 2) ||
        has(goal, "nb_setarg", 3) ||
        ((has(goal, "nb_linkval", 2) || has(goal, "b_setval", 2)) && !is_atom(raw_arg(goal, 1))))
        return reason(r, "mutable_operation", pl_name(goal), pl_arity(goal));
    if (pl_phrase_call(pl_name(goal), pl_arity(goal))) {
        /* Inspect the predicate with both list arguments. A rule named
         * p//1 can have different effects from p/1. Neither a grammar
         * action nor an unknown nonterminal is a simple application. */
        Term *rule = static_target(raw_arg(goal, 0), &module, scope);
        if (!rule || pl_tag(rule) != FUNCTOR ||
            !pl_nonterminal(p, pl_name(rule), pl_arity(rule)))
            return reason(r, "unresolved_call", pl_name(goal), pl_arity(goal));
        Term *out = pl_arity(goal) == 3 ? raw_arg(goal, 2) : cell(&p->scratch, PL_NIL, 0);
        Term *args[] = {raw_arg(goal, 1), out};
        Term *applied = pl_extend_arguments(&p->scratch, rule, args, 2);
        return applied && mutable_goal(p, applied, module, scope, depth + 1, r);
    }
    if (has(goal, "db_snapshot_call", 2))
        return reason(r, "unresolved_call", pl_name(goal), pl_arity(goal));
    unsigned mask = meta_arguments(p, goal);
    if (!mask)
        return false;
    if (!pl_first_visit(p, &scope->controls, goal, module))
        return false;
    if (pl_arity(goal) > 1 && !strcmp(pl_name(goal), "call")) {
        Term *plain = static_target(raw_arg(goal, 0), &module, scope);
        if (!plain || !pl_callable(plain) || pl_arity(goal) > 8)
            return reason(r, "unresolved_call", pl_name(goal), pl_arity(goal));
        Term *applied = pl_extend_call(&p->scratch, plain, goal);
        return applied && mutable_goal(p, applied, module, scope, depth + 1, r);
    }
    bool found = false;
    for (unsigned i = 0; mask && (r || !found); ++i, mask >>= 1)
        if (mask & 1)
            found |= mutable_goal(p, raw_arg(goal, i), module, scope, depth + 1, r);
    return found;
}
static bool mutable_walk(Pl *p, Term *t, Reasons *r) {
    PlMap visited = {0};
    ArenaMark saved = arena_mark(&p->scratch);
    Inspection scope = {.procedures = &visited};
    bool result = mutable_goal(p, t, NULL, &scope, 0, r);
    arena_reset(&p->scratch, saved);
    return result;
}
bool pl_mutable_query(Pl *p, Term *t) {
    return mutable_walk(p, t, NULL);
}
bool pl_mutable_reasons(Pl *p, Term *t, PlMutableNote note, void *context) {
    Reasons r = {.note = note, .context = context};
    return mutable_walk(p, t, &r);
}
