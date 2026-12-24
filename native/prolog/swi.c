#include "internal.h"
#ifdef __GLIBC__
#include <malloc.h>
#endif

static bool swi_terms(Pl *p, Term *call, bool *found) {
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
        return pl_compute(p, left ? a : right ? b : c, sum);
    }
    return pl_host_text(p, call, found);
}

static const PlSignature builtin_paths[] = {
    {"exists_file", 1, PL_COMMAND},         {"exists_directory", 1, PL_COMMAND},    {"is_absolute_file_name", 1, PL_COMMAND},
    {"file_directory_name", 2, PL_COMMAND}, {"file_base_name", 2, PL_COMMAND},
    {"access_file", 2, PL_COMMAND},         {"file_name_extension", 3, PL_COMMAND}, {"directory_file_path", 3, PL_COMMAND},
    {"delete_file", 1, PL_COMMAND},         {"delete_directory", 1, PL_COMMAND},
    {"make_directory", 1, PL_COMMAND},      {"rename_file", 2, PL_COMMAND},         {"same_file", 2, PL_COMMAND},
    {"size_file", 2, PL_COMMAND},           {"time_file", 2, PL_COMMAND},           {"directory_files", 2, PL_COMMAND},
    {"read_link", 3, PL_COMMAND},           {"tmp_file", 2, PL_COMMAND},            {"tmp_directory", 2, PL_COMMAND},
    {"getenv", 2, PL_COMMAND},              {"setenv", 2, PL_COMMAND},              {"unsetenv", 1, PL_COMMAND},
    {"sleep", 1, PL_COMMAND}};
static const PlSignature builtin_globals[] = {{"b_setval", 2, PL_COMMAND},  {"b_getval", 2, PL_COMMAND},
                                              {"nb_delete", 1, PL_COMMAND},  {"nb_setarg", 3, PL_ASSIGNS},
                                              {"setarg", 3, PL_ASSIGNS},     {"nb_linkarg", 3, PL_ASSIGNS},
                                              {"$global", 1, PL_ANSWERS},
                                              {"nb_current", 2, PL_ANSWERS}, {"nb_getval", 2, PL_COMMAND},
                                              {"nb_setval", 2, PL_COMMAND},  {"nb_linkval", 2, PL_COMMAND}};
static const PlSignature builtin_host[] = {{"get_time", 1, PL_COMMAND},
                                           {"statistics", 2, PL_COMMAND},
                                           {"stamp_date_time", 3, PL_COMMAND},
                                           {"date_time_stamp", 2, PL_COMMAND},
                                           {"format_time", 3, PL_COMMAND},
                                           {"format_time", 4, PL_COMMAND},
                                           {"setlocale", 3, PL_COMMAND},
                                           {"collation_key", 2, PL_COMMAND},
                                           {"re_replace", 4, PL_COMMAND}};
static bool goal_at(Pl *, Goal *, Term *);
static bool static_clauses(Pl *, Goal *, Term *);
static bool count_message(Pl *, Goal *, Term *);
static bool trim_stacks(Pl *, Goal *, Term *);
static bool nth_clause(Pl *, Goal *, Term *);
static bool redefine(Pl *, Goal *, Term *);
static const PlSignature extra[] = {
    {"atomics_to_string", 2, PL_COMMAND},
    {"atomics_to_string", 3, PL_COMMAND},
    {"term_size", 2, PL_COMMAND},
    {"term_singletons", 2, PL_COMMAND},
    {"compound_name_arguments", 3, PL_COMMAND},
    {"compound_name_arity", 3, PL_COMMAND},
    {"plus", 3, PL_COMMAND},
    {"succ", 2, PL_COMMAND},
    {"between", 3, PL_ANSWERS},
    {"msort", 2},
    {"findall", 4},
    {"duplicate_term", 2},
    {"not", 1},
    {"ignore", 1},
    {"assert", 1},
    {"assert", 2},
    {"nth_clause", 3, PL_ANSWERS, nth_clause},
    {"redefine_system_predicate", 1, PL_COMMAND, redefine},
    {"term_to_atom", 2, PL_COMMAND},
    {"fast_term_serialized", 2, PL_COMMAND},
    {"fast_read", 2, PL_COMMAND},
    {"fast_write", 2, PL_COMMAND},
    {"term_hash", 2, PL_COMMAND},
    {"numbervars", 3, PL_COMMAND},
    {":", 2},
    {"format", 1},
    {"with_output_to", 2},
    {"format", 2},
    {"format", 3},
    {"print", 1},
    {"print", 2},
    {"tab", 1, PL_COMMAND},
    {"tab", 2, PL_COMMAND},
    {"write_length", 3, PL_COMMAND},
    {"line_count", 2, PL_COMMAND},
    {"line_position", 2, PL_COMMAND},
    {"character_count", 2, PL_COMMAND},
    {"byte_count", 2, PL_COMMAND},
    {"set_stream", 2, PL_COMMAND},
    {"seek", 4, PL_COMMAND},
    {"read_string", 5, PL_COMMAND},
    {"peek_string", 3, PL_COMMAND},
    {"read_pending_codes", 3, PL_COMMAND},
    {"read_pending_chars", 3, PL_COMMAND},
    {"fill_buffer", 1, PL_COMMAND},
    {"copy_stream_data", 2, PL_COMMAND},
    {"copy_stream_data", 3, PL_COMMAND},
    {"open_null_stream", 1, PL_COMMAND},
    {"set_end_of_stream", 1, PL_COMMAND},
    {"prompt", 2, PL_COMMAND},
    {"prompt1", 1, PL_COMMAND},
    {"flag", 3, PL_COMMAND},
    {"put_attr", 3, PL_SUSPENDS},
    {"get_attr", 3, PL_ATTRIBUTES},
    {"del_attr", 2, PL_SUSPENDS},
    {"del_attrs", 1, PL_ATTRIBUTES},
    {"attvar", 1, PL_ATTRIBUTES},
    {"copy_term_nat", 2, PL_ATTRIBUTES},
    {"unifiable", 3},
    {"same_term", 2},
    {"copy_term", 3, PL_ATTRIBUTES},
    {"frozen", 2, PL_ATTRIBUTES},
    {"garbage_collect", 0, PL_COMMAND},
    {"garbage_collect_atoms", 0, PL_COMMAND},
    {"trim_stacks", 0, PL_COMMAND, trim_stacks},
    {"$count_message", 1, PL_COMMAND, count_message},
    {"$hold_names", 0, PL_COMMAND},
    {"$current_atom", 1, PL_ANSWERS},
    {"current_arithmetic_function", 1, PL_ANSWERS},
    {"garbage_collect_clauses", 0, PL_COMMAND},
    {"source_file", 2, PL_ANSWERS},
    {"term_attvars", 2, PL_ATTRIBUTES},
    {"freeze", 2, PL_SUSPENDS},
    {"dif", 2, PL_SUSPENDS},
    {"$clpfd", 1, PL_SUSPENDS},
    {"$suspend", 2, PL_SUSPENDS},
    {"$waiting", 2, PL_ATTRIBUTES},
    {"$residue_mark", 1, PL_SUSPENDS},
    {"$residue_variables", 2, PL_SUSPENDS},
    {"$host_service", 1, PL_COMMAND},
    {"$concurrent_and", 3},
    {"$py_call", 3, PL_COMMAND},
    {"$py_is_object", 1, PL_COMMAND},
    {"$expand_phrase", 2, PL_COMMAND},
    {"ensure_loaded", 1},
    {"load_files", 1},
    {"load_files", 2},
    {"open_string", 2, PL_COMMAND},
    {"read_string", 3, PL_COMMAND},
    {"is_stream", 1, PL_COMMAND},
    {"writeln", 1},
    {"writeln", 2},
    {"use_module", 1},
    {"use_module", 2},
    {"consult", 1},
    {"[|]", 2},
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
    {"dynamic", 1, PL_COMMAND, pl_declare},
    {"multifile", 1, PL_COMMAND, pl_declare},
    {"discontiguous", 1, PL_COMMAND, pl_declare},
    {"non_terminal", 1, PL_COMMAND, pl_declare},
    {"thread_local", 1, PL_COMMAND, pl_declare},
    {"public", 1, PL_COMMAND, pl_declare},
    {"volatile", 1, PL_COMMAND, pl_declare},
    {"noprofile", 1, PL_COMMAND, pl_declare},
    {"det", 1, PL_COMMAND, pl_declare},
    {"module_transparent", 1, PL_COMMAND, pl_declare},
    {"meta_predicate", 1, PL_COMMAND, pl_declare_meta},
    {"initialization", 1, PL_COMMAND, pl_initialization},
    {"$initialization", 2, PL_COMMAND, pl_initialization},
    {"current_module", 1, PL_ANSWERS, pl_current_module},
    {"module_property", 2, PL_ANSWERS, pl_module_property},
    {"set_module", 1, PL_COMMAND, pl_set_module},
    {"import_module", 2, PL_ANSWERS, pl_import_modules},
    {"add_import_module", 3, PL_COMMAND, pl_add_import_module},
    {"delete_import_module", 2, PL_COMMAND, pl_delete_import_module},
    {"export", 1, PL_COMMAND, pl_export},
    {"import", 1, PL_COMMAND, pl_import},
    {"context_module", 1, PL_COMMAND, pl_context_module},
    {"module", 1, PL_COMMAND, pl_source_modules},
    {"$set_source_module", 1, PL_COMMAND, pl_source_modules},
    {"$set_source_module", 2, PL_COMMAND, pl_source_modules},
    {"$current_source_module", 1, PL_COMMAND, pl_source_modules},
    {"$current_typein_module", 1, PL_COMMAND, pl_source_modules},
    {"$goal_at", 3, PL_COMMAND, goal_at},
    {"$static_clauses", 2, PL_COMMAND, static_clauses},
    {"reexport", 1},
    {"reexport", 2},
    {"table", 1, PL_COMMAND},
    {"untable", 1, PL_COMMAND},
    {"abolish_all_tables", 0, PL_COMMAND},
    {"clause", 3},
    {"clause_property", 2, PL_ANSWERS},
    {"asserta", 2},
    {"assertz", 2},
    {"erase", 1},
    {"predicate_property", 2, PL_ANSWERS},
    {"db_snapshot_scope", 2},
    {"db_snapshot_call", 2},
    {"db_snapshot_clause", 3},
    {"is_list", 1},
    {"string", 1},
    {"string_codes", 2, PL_COMMAND},
    {"string_chars", 2, PL_COMMAND},
    {"atom_string", 2, PL_COMMAND},
    {"$load_goal", 2, PL_COMMAND},
    {"$load_outcome", 2, PL_COMMAND},
    {"$load_terms", 2, PL_COMMAND},
    {"$load_end", 1, PL_COMMAND},
    {"$load_context", 2, PL_COMMAND},
    {"$load_clauses", 1, PL_COMMAND},
    {"$load_defines", 3, PL_COMMAND},
    {"$expansion_hooks", 3, PL_COMMAND},
    {"$goal_hooks", 2, PL_COMMAND},
    {"$goal_arguments", 4, PL_COMMAND},
    {"$dcg_clause", 2, PL_COMMAND},
    {"$nonterminal", 3, PL_COMMAND},
    {"atomic_list_concat", 2, PL_COMMAND},
    {"cyclic_term", 1},
    {"*->", 2},
    {"$", 0},
    {"$", 1},
    {"length", 2, PL_ANSWERS},
    {"variant_hash", 2},
    {"=@=", 2},
    {"\\=@=", 2},
    {"string_length", 2, PL_COMMAND},
    {"upcase_atom", 2, PL_COMMAND},
    {"downcase_atom", 2, PL_COMMAND},
    {"string_upper", 2, PL_COMMAND},
    {"string_lower", 2, PL_COMMAND},
    {"char_type", 2, PL_ANSWERS},
    {"code_type", 2, PL_ANSWERS},
    {"$text", 4, PL_COMMAND},
    {"$write_term", 4, PL_COMMAND},
    {"string_concat", 3},
    {"string_to_atom", 2, PL_COMMAND},
    {"create_prolog_flag", 3, PL_COMMAND},
    {"sub_string", 5},
    {"split_string", 4, PL_COMMAND},
    {"atom_to_term", 3, PL_COMMAND},
    {"atomic_list_concat", 3, PL_COMMAND},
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
static const PlSignature *entry(const PlSignature *table, size_t n, Name name, unsigned arity) {
    for (size_t i = 0; i < n; ++i)
        if (table[i].arity == arity && !strcmp(table[i].name, name))
            return &table[i];
    return NULL;
}
static bool listed(const PlSignature *table, size_t n, Name name, unsigned arity) {
    return entry(table, n, name, arity) != NULL;
}
#define SIGNATURES(table) table, sizeof(table) / sizeof(*(table))
bool pl_swi_iso(Name name, unsigned arity) {
    return listed(SIGNATURES(iso_flagged), name, arity);
}

static bool active_host(const Pl *p, Name name) {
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
                           !strcmp(name, "use_module") || !strcmp(name, "load_files") ||
                           !strcmp(name, "reexport"))) ||
           (arity == 2 && (!strcmp(name, "use_module") || !strcmp(name, "load_files") ||
                           !strcmp(name, "reexport") || !strcmp(name, "[|]")));
}
bool pl_global_name(Name name, unsigned arity) {
    return (*name == 'n' || *name == 'b' || *name == 's' || *name == '$') &&
           listed(SIGNATURES(builtin_globals), name, arity);
}
bool pl_swi_known(const Pl *p, Name name, unsigned arity) {
    return listed(SIGNATURES(extra), name, arity) || host_op(p, name, arity) ||
           pl_global_name(name, arity) || pl_path_name(name, arity);
}
void pl_swi_rows(Pl *p, Rows *rows, Term *indicator) {
    pl_signature_rows(p, rows, indicator, SIGNATURES(extra));
    pl_signature_rows(p, rows, indicator, SIGNATURES(builtin_globals));
    pl_signature_rows(p, rows, indicator, SIGNATURES(builtin_paths));
    for (size_t i = 0; i < sizeof(builtin_host) / sizeof(*builtin_host); ++i)
        if (active_host(p, builtin_host[i].name))
            pl_signature_rows(p, rows, indicator, &builtin_host[i], 1);
}
const PlSignature *pl_swi_signature(Name name, unsigned arity) {
    const PlSignature *s = entry(SIGNATURES(extra), name, arity);
    if (!s)
        s = entry(SIGNATURES(builtin_paths), name, arity);
    if (!s)
        s = entry(SIGNATURES(builtin_globals), name, arity);
    return s ? s : entry(SIGNATURES(builtin_host), name, arity);
}
#undef SIGNATURES
/* Those with an operation of their own are numbered from 1 on. */
uint32_t pl_swi_number(const PlSignature *s) {
    return (uint32_t)(s - extra) + 1;
}
PlOperation pl_swi_operation(uint32_t number) {
    return number ? extra[number - 1].run : NULL;
}

/* The module is a coordinate of the predicate, never part of its name.
 * A qualified program clause has the same head slots as an unqualified one.
 * Whatever is no name before a colon is not of the type TYPE. */
Term *pl_strip_module_as(Pl *p, Term *t, Name *module, const char *type) {
    PlRound round = {0};
    while (has(t, ":", 2)) {
        Term *m = arg(t, 0);
        bool cyclic = pl_comes_back(&round, t);
        if (cyclic || !is_atom(m)) {
            pl_type(p, cyclic ? "acyclic_term" : type, cyclic ? t : m);
            return NULL;
        }
        *module = has(m, "user", 0) ? NULL : pl_name(m);
        t = arg(t, 1);
    }
    return t;
}
Term *pl_strip_module(Pl *p, Term *t, Name *module) {
    return pl_strip_module_as(p, t, module, "atom");
}

/* T without the modules that are named before it, where they make no
 * difference: all modules have the same operators. Anything else before a
 * colon stays, for the caller to refuse. */
Term *pl_without_modules(Pl *p, Term *t) {
    PlRound round = {0};
    while (pl_swi(p) && has(t, ":", 2) && is_atom(arg(t, 0)) && !pl_comes_back(&round, t))
        t = arg(t, 1);
    return t;
}

static bool transaction_name(Name name, unsigned arity) {
    return (arity == 1 && (!strcmp(name, "transaction") || !strcmp(name, "snapshot"))) ||
           (arity == 2 && !strcmp(name, "transaction"));
}

/* X is what a scope reads before its goal runs: the name of a mutex, or
 * the options of a transaction. */
bool pl_check_scope(Pl *p, Name name, unsigned arity, Term *x) {
    if (!strcmp(name, "with_mutex"))
        return is_atom(x) || pl_type(p, "mutex", x);
    if (arity != 2 || strcmp(name, "transaction"))
        return true;
    Term **options;
    size_t n;
    if (!pl_items(p, x, false, &options, &n))
        return false;
    for (size_t i = 0; i < n; ++i) {
        Term *opt = options[i];
        if (pl_tag(opt) == VARIABLE)
            return pl_instantiation(p);
        if (has(opt, "bulk", 1) && !has(arg(opt, 0), "true", 0) && !has(arg(opt, 0), "false", 0))
            return pl_type(p, "bool", arg(opt, 0));
    }
    return true;
}

PlModuleUse pl_module_use(Pl *p, Name name, unsigned arity) {
#define IS(text, n) (arity == (n) && !strcmp(name, text))
    if (IS("freeze", 2) || IS("format", 2) || IS("format", 3))
        /* The arguments of a format can hold goals. */
        return (PlModuleUse){0, 1u << (arity - 1)};
    /* A partial application can have the same spelling and arity as
     * a protected built-in. Only its eventual arity selects a predicate. */
    if ((arity > 1 && !strcmp(name, "call")) || transaction_name(name, arity) ||
        pl_clause_operation(p, name, arity) || pl_phrase_call(name, arity) ||
        IS("predicate_property", 2) || IS("current_predicate", 1) || IS("source_file", 2))
        return (PlModuleUse){0, 1};
    if (pl_load_operation(name, arity))
        return (PlModuleUse){0, *name == '[' ? 3 : 1};
    PlOperation run = pl_operation(p, name, arity);
    if (run && (run == pl_declare || run == pl_declare_meta || run == pl_initialization ||
                run == pl_set_module || run == pl_export || run == pl_import ||
                run == pl_context_module || run == nth_clause || run == redefine))
        return (PlModuleUse){0, 1};
    unsigned goals = 0;
    if (IS("with_mutex", 2) || IS("with_output_to", 2) || IS("db_snapshot_scope", 2) ||
        pl_collects(p, name, arity))
        goals = 2;
    else if (IS("call", 1) || IS("\\+", 1) || IS("$", 1) || IS("once", 1) || IS("not", 1) ||
             IS("ignore", 1))
        goals = 1;
    else if (pl_branch(pl_name_opcode(p, name, arity)) || IS("forall", 2) || IS("call_cleanup", 2))
        goals = 3;
    else if (IS("catch", 3))
        goals = 5;
    else if (IS("setup_call_cleanup", 3))
        goals = 7;
    else if (IS("setup_call_catcher_cleanup", 4))
        goals = 11;
    return (PlModuleUse){goals, 0};
#undef IS
}

/* Resolve calls at the leaves of a control expression. Data arguments
 * such as X in write(X) retain their original syntax and identity. */
static PlGoalMap qualified;
static Term *qualify_arguments(Pl *p, Name module, Term *t) {
    PlModuleUse use = pl_module_use(p, pl_name(t), pl_arity(t));
    if (!use.goals && !use.named)
        return t;
    Term *result = pl_named(p, pl_name(t), pl_arity(t));
    for (unsigned i = 0; i < pl_arity(t); ++i) {
        Term *child = raw_arg(t, i);
        if ((use.named >> i & 1) && !has(deref(child), ":", 2))
            child = binary(p, ":", atom(p, module), child);
        else if ((use.goals >> i & 1) && !(child = pl_map_goals(p, child, qualified, &module)))
            return NULL;
        *pl_arg_slot(result, i) = child;
    }
    return result;
}
/* The goal T as the module of this name calls it. */
static Term *qualified(Pl *p, Term *t, PlInside *in, void *data) {
    Name from = *(const Name *)data;
    if (has(t, ":", 2))
        return t;
    Term *module = atom(p, from);
    if (pl_tag(t) == VARIABLE)
        return binary(p, ":", module, t);
    if (!pl_callable(t))
        return t;
    /* A definition may answer the call, so the module resolves it when it
     * runs. Compiled control and protected built-ins, which no definition
     * can replace, are fixed here with their meta arguments. A name with a
     * definition is therefore not protected. */
    Name name = pl_name(t);
    unsigned arity = pl_arity(t);
    if (pl_name_opcode(p, name, arity) == CALL) {
        Pred *pred = pl_pred_in(p, from, name, arity, false);
        if ((pred && pred->defined) || !pl_protected(p, name, arity))
            return binary(p, ":", module, t);
    }
    in->goals = pl_module_use(p, name, arity).goals;
    return in->goals ? t : qualify_arguments(p, from, t);
}
Term *pl_module_body(Pl *p, Name module, Term *body) {
    return module ? pl_map_goals(p, body, qualified, &module) : body;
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
    return pl_rows(g, rows);
}

/* How the built-ins use their arguments, one character for each as
 * meta_predicate/1 says it: a digit is a goal that lacks so many arguments,
 * ^ a goal after Variable^, / the body of a grammar, and : needs the module. */
static const struct {
    Name name, uses;
} builtin_uses[] = {
    {"\\+", "0"}, {"$", "0"}, {"[|]", ":+"}, {"@", "0+"}, {"->", "00"}, {"*->", "00"}, {",", "00"},
    {";", "00"}, {"abolish_table_subgoals", ":"}, {"apply", ":+"}, {"assert", ":"},
    {"assert", ":-"}, {"asserta", ":"}, {"asserta", ":-"}, {"assertz", ":"}, {"assertz", ":-"},
    {"at_halt", "0"}, {"autoload", ":"}, {"autoload", ":+"}, {"bagof", "?^-"}, {"call", "0"},
    {"call_cleanup", "00"}, {"call_residue_vars", "0-"}, {"call_with_depth_limit", "0+-"},
    {"call_with_inference_limit", "0+-"}, {"catch", "0?0"}, {"catch_with_backtrace", "0?0"},
    {"clause", ":?"}, {"clause", ":??"}, {"compile_predicates", ":"}, {"consult", ":"},
    {"current_op", "++:"}, {"current_predicate", "?:"}, {"current_table", ":-"},
    {"db_snapshot_call", "+0"}, {"db_snapshot_scope", "-0"}, {"det", ":"},
    {"discontiguous", ":"}, {"dynamic", ":"}, {"dynamic", ":+"}, {"engine_create", "?0-"},
    {"engine_create", "?0-+"}, {"ensure_loaded", ":"}, {"findall", "?0-"}, {"findall", "?0-?"},
    {"findnsols", "+?0-"}, {"findnsols", "+?0-?"}, {"forall", "00"}, {"format", "+:"},
    {"format", "++:"}, {"format_predicate", "+0"}, {"freeze", "?0"}, {"ignore", "0"},
    {"initialization", "0"}, {"initialization", "0+"}, {"load_files", ":"}, {"load_files", ":+"},
    {"module_transparent", ":"}, {"multifile", ":"}, {"non_terminal", ":"}, {"noprofile", ":"},
    {"not", "0"}, {"nth_clause", ":??"}, {"notrace", "0"}, {"on_signal", "+::"}, {"once", "0"}, {"op", "++:"},
    {"phrase", "/?"}, {"phrase", "/??"}, {"predicate_property", ":?"}, {"public", ":"},
    {"redefine_system_predicate", ":"},
    {"reexport", ":"}, {"reexport", ":+"}, {"reset", "0?-"}, {"retract", ":"},
    {"retractall", ":"}, {"setof", "?^-"}, {"setup_call_catcher_cleanup", "00?0"},
    {"setup_call_cleanup", "000"}, {"sig_atomic", "0"}, {"snapshot", "0"}, {"source_file", ":?"},
    {"table", ":"}, {"thread_create", "0-"}, {"thread_create", "0?+"}, {"thread_idle", "0+"},
    {"thread_local", ":"}, {"thread_signal", "+0"}, {"thread_update", "0:"},
    {"thread_wait", "0:"}, {"tnot", "0"}, {"transaction", "0"}, {"transaction", "00+"},
    {"undo", "0"}, {"untable", ":"}, {"use_module", ":"}, {"use_module", ":+"},
    {"volatile", ":"}, {"with_mutex", "+0"}, {"with_output_to", "+0"}, {"with_tty_raw", "0"}};
/* NULL for a predicate that does not say it. */
static Name argument_uses(Pl *p, const Pred *pred, Name name, unsigned arity) {
    if (pred && pred->defined)
        return pred->uses;
    if (arity > 1 && arity < 10 && !strcmp(name, "call")) {
        char uses[] = "?????????";
        uses[0] = (char)('0' + arity - 1);
        uses[arity] = 0;
        return intern(p, uses);
    }
    for (size_t i = 0; i < sizeof(builtin_uses) / sizeof(*builtin_uses); i++)
        if (strlen(builtin_uses[i].uses) == arity && !strcmp(builtin_uses[i].name, name))
            return builtin_uses[i].uses;
    return NULL;
}
static Term *use(Pl *p, char c) {
    char name[] = {c, 0};
    return c >= '0' && c <= '9' ? integer(p, c - '0') : atom(p, c == '/' ? "//" : name);
}
static Name module_of(Term *name) {
    return has(name, "user", 0) ? NULL : pl_name(name);
}
/* '$goal_arguments'(+Module, +Name, +Arity, -Uses) for a predicate that has
 * goals as arguments. */
static bool goal_arguments(Pl *p, Term *t) {
    Name name = pl_name(arg(t, 1));
    unsigned arity = (unsigned)pl_i64(arg(t, 2));
    Pred *pred = pl_lookup_procedure(p, module_of(arg(t, 0)), name, arity);
    Name uses = argument_uses(p, pred, name, arity);
    if (!uses || !strpbrk(uses, "0123456789^"))
        return false;
    Term *list = nil(p);
    for (size_t i = arity; i--;)
        list = cons(p, use(p, uses[i]), list);
    return unify(p, arg(t, 3), list);
}
/* '$goal_at'(:Goal, +Module, -Call): the goal as its own module finds the
 * predicates, but with the arguments that depend on a module as Module has
 * them. */
static Term *placed(Pl *p, Term *t, PlInside *in, void *data) {
    Name context = *(const Name *)data, lookup = in->module ? module_of(in->module) : NULL;
    if (!(t = pl_strip_module(p, t, &lookup)))
        return NULL;
    if (pl_tag(t) == VARIABLE) {
        pl_instantiation(p);
        return NULL;
    }
    if (!pl_callable(t)) {
        pl_type(p, "callable", t);
        return NULL;
    }
    Name name = pl_name(t);
    unsigned arity = pl_arity(t);
    if (pl_branch(pl_name_opcode(p, name, arity))) {
        *in = (PlInside){atom(p, lookup ? lookup : "user"), 3};
        return t;
    }
    Name module = context ? context : intern(p, "user");
    const Pred *pred = pl_lookup_procedure(p, lookup, name, arity);
    if (!pred || !pred->defined)
        return pl_reserved(p, name, arity)
                   ? qualify_arguments(p, module, t)
                   : binary(p, ":", atom(p, lookup ? lookup : "user"), t);
    Term *call = pl_named(p, name, arity);
    for (unsigned i = 0; i < arity; i++) {
        Term *x = raw_arg(t, i);
        bool own = i < 64 && pred->meta_arguments >> i & 1 && !has(deref(x), ":", 2);
        *pl_arg_slot(call, i) = own ? binary(p, ":", atom(p, module), x) : x;
    }
    return binary(p, ":", atom(p, lookup ? lookup : "user"), call);
}
static bool goal_at(Pl *p, Goal *g, Term *t) {
    (void)g;
    Term *module = arg(t, 1);
    if (pl_tag(module) == VARIABLE)
        return pl_instantiation(p);
    if (!is_atom(module))
        return pl_type(p, "module", module);
    Name context = module_of(module);
    Term *call = pl_map_goals(p, arg(t, 0), placed, &context);
    return call && unify(p, arg(t, 2), call);
}
/* '$static_clauses'(:Indicator, +Clauses): what a predicate that belongs to
 * no text consists of. */
static bool static_clauses(Pl *p, Goal *g, Term *t) {
    (void)g;
    Pred *pred = pl_by_indicator(p, arg(t, 0), true);
    Term **clauses;
    size_t n;
    if (!pred || !pl_items(p, arg(t, 1), false, &clauses, &n))
        return false;
    Name text = p->source_origin;
    struct PlReload *reload = p->reload;
    p->source_origin = NULL;
    p->reload = NULL;
    bool ok = true;
    for (size_t i = 0; ok && i < n; i++)
        ok = pl_add(p, pred->module ? binary(p, ":", atom(p, pred->module), clauses[i])
                                    : clauses[i], false, PL_SOURCE);
    p->source_origin = text;
    p->reload = reload;
    pred->defined = true;
    return ok;
}
static bool stands(const Clause *c) {
    return c->died == UINT64_MAX && !c->hidden;
}
static Term *general_head(Pl *p, const Pred *pred) {
    Term *head = pl_named(p, pred->name, pred->arity);
    for (unsigned i = 0; i < pred->arity; i++)
        *pl_arg_slot(head, i) = variable(p);
    return head;
}
/* nth_clause(?Head, ?N, ?Reference) counts the clauses that a predicate has
 * now. A reference says which one of which predicate it is. */
static bool nth_clause(Pl *p, Goal *g, Term *t) {
    Term *n = arg(t, 1), *ref = arg(t, 2);
    if (pl_tag(n) != VARIABLE && pl_tag(n) != INTEGER)
        return pl_type(p, "integer", n);
    Term *head = arg(t, 0);
    Name module = NULL;
    while (has(head, ":", 2) && is_atom(arg(head, 0))) {
        module = module_of(arg(head, 0));
        head = arg(head, 1);
    }
    Clause *given = NULL;
    if (pl_tag(ref) != VARIABLE && !(given = pl_dereference(p, ref)))
        return false;
    bool open = pl_tag(head) == VARIABLE || has(head, ":", 2);
    if (!open && !pl_callable(head))
        return pl_type(p, "callable", head);
    if (open && !given)
        return pl_tag(head) == VARIABLE && pl_instantiation(p);
    Pred *pred = open ? given->owner
                      : pl_effective_pred(pl_lookup_procedure(p, module, pl_name(head), pl_arity(head)));
    if (!pred || (given && given->owner != pred))
        return false;
    if (open) {
        Term *found = general_head(p, pred);
        if (pred->module != module || pl_tag(head) != VARIABLE)
            found = binary(p, ":", atom(p, pred->module ? pred->module : "user"), found);
        if (!unify(p, head, found))
            return false;
    }
    Rows rows = {0};
    int64_t at = 0;
    for (Link *l = pred->all.first; l; l = l->next) {
        if (!stands(l->clause))
            continue;
        ++at;
        if (given ? l->clause == given : pl_tag(n) == INTEGER && pl_i64(n) == at)
            return unify(p, n, integer(p, at)) && unify(p, ref, pl_reference(p, l->clause));
        if (!given && pl_tag(n) == VARIABLE)
            pl_add_row(p, &rows, arg(t, 0), integer(p, at), pl_reference(p, l->clause));
    }
    return pl_rows(g, rows);
}
/* The program can define the predicate from now on, although it is one of the
 * system's. */
static bool redefine(Pl *p, Goal *g, Term *t) {
    (void)g;
    Name module = NULL;
    Term *head = pl_strip_module(p, arg(t, 0), &module);
    if (!head)
        return false;
    if (pl_tag(head) == VARIABLE)
        return pl_instantiation(p);
    if (!pl_callable(head))
        return pl_type(p, "callable", head);
    pl_pred_in(p, module, pl_name(head), pl_arity(head), true)->protected = false;
    p->redefines = true;
    return true;
}
bool pl_redefined(Pl *p, Name name, unsigned arity) {
    const Pred *pred = pl_pred_in(p, NULL, name, arity, false);
    return pred && !pred->protected;
}
/* '$count_message'(+Kind): statistics/2 knows how many errors and warnings
 * were printed. */
static bool count_message(Pl *p, Goal *g, Term *t) {
    (void)g;
    p->statistics.errors += has(arg(t, 0), "error", 0);
    p->statistics.warnings += has(arg(t, 0), "warning", 0);
    return true;
}
/* What a collection frees goes back to the system. */
static bool trim_stacks(Pl *p, Goal *g, Term *t) {
    (void)g;
    (void)t;
    bool ok = pl_ask_collection(p);
#ifdef __GLIBC__
    malloc_trim(0);
#endif
    return ok;
}
static Term *meta_declaration(Pl *p, Name name, Name uses) {
    unsigned arity = (unsigned)strlen(uses);
    Term *head = functor(p, name, arity);
    for (unsigned i = 0; i < arity; i++)
        *pl_arg_slot(head, i) = use(p, uses[i]);
    return head;
}

/* A predicate as MODULE sees it: a definition, a built-in, or neither. */
typedef struct {
    Name module, name;
    unsigned arity;
    const Pred *pred;
    bool builtin;
} Subject;
static Subject subject(Pl *p, Name module, Name name, unsigned arity) {
    const Pred *pred = pl_lookup_procedure(p, module, name, arity);
    if (pred && !pred->defined)
        pred = NULL;
    /* A user definition of a built-in's name replaces the built-in. */
    return (Subject){module, name, arity, pred, !pred && pl_reserved(p, name, arity)};
}
/* The properties, as far as an unbound second argument enumerates them, and
 * the ones that have to be asked for. */
enum {
    INTERPRETED, VISIBLE, BUILT_IN, EXPORTED, FOREIGN, STATIC_PREDICATE, DYNAMIC_PREDICATE,
    VOLATILE, THREAD_LOCAL, IMPORTED_FROM, MULTIFILE_PREDICATE, DISCONTIGUOUS_PREDICATE,
    TRANSPARENT, META_PREDICATE, PUBLIC, NOPROFILE, DETERMINISTIC,
    SOURCE_FILE, SOURCE_LINE, CLAUSE_COUNT, RULE_COUNT, GENERATION, ISO_BUILTIN, DEFINED, TABLED,
    TABLED_HOW, NON_TERMINAL, SIZE, ENUMERATED,
    AUTOLOADED = ENUMERATED, UNDEFINED, IMPLEMENTATION, PROPERTIES
};
static const PlSignature property_names[PROPERTIES] = {
    [INTERPRETED] = {"interpreted", 0}, [VISIBLE] = {"visible", 0}, [BUILT_IN] = {"built_in", 0},
    [EXPORTED] = {"exported", 0}, [FOREIGN] = {"foreign", 0}, [STATIC_PREDICATE] = {"static", 0},
    [DYNAMIC_PREDICATE] = {"dynamic", 0}, [VOLATILE] = {"volatile", 0},
    [THREAD_LOCAL] = {"thread_local", 0}, [IMPORTED_FROM] = {"imported_from", 1},
    [MULTIFILE_PREDICATE] = {"multifile", 0}, [DISCONTIGUOUS_PREDICATE] = {"discontiguous", 0},
    [TRANSPARENT] = {"transparent", 0}, [META_PREDICATE] = {"meta_predicate", 1},
    [PUBLIC] = {"public", 0}, [NOPROFILE] = {"noprofile", 0}, [DETERMINISTIC] = {"det", 0},
    [SOURCE_FILE] = {"file", 1}, [SOURCE_LINE] = {"line_count", 1},
    [CLAUSE_COUNT] = {"number_of_clauses", 1}, [RULE_COUNT] = {"number_of_rules", 1},
    [GENERATION] = {"last_modified_generation", 1}, [ISO_BUILTIN] = {"iso", 0},
    [DEFINED] = {"defined", 0}, [TABLED] = {"tabled", 0}, [TABLED_HOW] = {"tabled", 1},
    [NON_TERMINAL] = {"non_terminal", 0}, [SIZE] = {"size", 1}, [AUTOLOADED] = {"autoload", 1},
    [UNDEFINED] = {"undefined", 0}, [IMPLEMENTATION] = {"implementation_module", 1}};
/* The clauses that a call sees, or only the rules among them. */
static int64_t count_clauses(Pl *p, const Pred *pred, bool rules) {
    Cursor cur = pl_cursor(p, (Pred *)pred, NULL);
    int64_t n = 0;
    for (const Clause *c; (c = pl_take(&cur));)
        n += !rules || c->code != &p->fact;
    return n;
}
/* The property number I as a term, or NULL if S does not have it. */
static Term *property(Pl *p, const Subject *s, unsigned i) {
    const Pred *pred = s->pred;
    bool defined = pred || s->builtin;
    /* Some of the built-ins are written in Prolog. */
    bool ours = s->builtin || (pred && pred->module && pl_system_module(p, pred->module));
    Name uses = defined ? argument_uses(p, pred, s->name, s->arity) : NULL;
    Name home = pred ? pred->module ? pred->module : "user" : "system";
    Term *value = NULL;
    bool holds = false;
    switch (i) {
    case INTERPRETED: holds = pred != NULL; break;
    case VISIBLE: holds = defined || pl_autoload_file(p, s->module, s->name, s->arity); break;
    case BUILT_IN: holds = ours; break;
    case EXPORTED: {
        const Pred *own = pred ? pl_pred_in(p, s->module, s->name, s->arity, false) : NULL;
        holds = own && own->exported;
        break;
    }
    case VOLATILE: holds = pred && pred->marks & PL_VOLATILE; break;
    case THREAD_LOCAL: holds = pred && pred->marks & PL_THREAD_LOCAL; break;
    case PUBLIC: holds = pred && pred->marks & PL_PUBLIC; break;
    case NOPROFILE: holds = pred && pred->marks & PL_NOPROFILE; break;
    case DETERMINISTIC: holds = pred && pred->marks & PL_DET; break;
    case FOREIGN: holds = s->builtin; break;
    case STATIC_PREDICATE: holds = defined && !(pred && pred->dynamic); break;
    case DYNAMIC_PREDICATE: holds = pred && pred->dynamic; break;
    case IMPORTED_FROM:
        if (defined && strcmp(home, s->module ? s->module : "user"))
            value = atom(p, home);
        break;
    case MULTIFILE_PREDICATE: holds = pred && pred->multifile; break;
    case DISCONTIGUOUS_PREDICATE: holds = pred && pred->discontiguous; break;
    case TRANSPARENT:
        holds = (uses && strpbrk(uses, "0123456789:^/")) || (pred && pred->marks & PL_TRANSPARENT);
        break;
    case META_PREDICATE:
        if (uses && *uses)
            value = meta_declaration(p, s->name, uses);
        break;
    case SOURCE_FILE:
    case SOURCE_LINE:
        for (const Link *l = pred ? pred->all.first : NULL; l && !value; l = l->next)
            if (l->clause->source && l->clause->died == UINT64_MAX)
                value = i == SOURCE_FILE ? atom(p, l->clause->source->file)
                                         : integer(p, l->clause->source->line);
        break;
    case CLAUSE_COUNT:
    case RULE_COUNT:
        if (pred && (pred->dynamic || pred->all.count))
            value = integer(p, count_clauses(p, pred, i == RULE_COUNT));
        break;
    case GENERATION:
        if (pred && (pred->dynamic || pred->all.count))
            value = integer(p, (int64_t)pred->revision);
        break;
    case ISO_BUILTIN: holds = s->builtin && pl_swi_iso(s->name, s->arity); break;
    case DEFINED: holds = defined; break;
    case TABLED: holds = pred && pred->tabled; break;
    case TABLED_HOW:
        if (pred && pred->tabled)
            value = atom(p, "variant");
        break;
    case NON_TERMINAL: holds = pred && pred->nonterminal; break;
    case SIZE:
        if (pred) {
            size_t bytes = sizeof(*pred);
            for (const Link *l = pred->all.first; l; l = l->next)
                bytes += sizeof(*l) + sizeof(*l->clause) + l->clause->bytes;
            value = integer(p, (int64_t)bytes);
        }
        break;
    case AUTOLOADED: {
        Name file = pl_autoload_file(p, s->module, s->name, s->arity);
        value = file ? atom(p, file) : NULL;
        break;
    }
    case UNDEFINED:
        holds = !defined && pl_pred_in(p, s->module, s->name, s->arity, false) &&
                !pl_autoload_file(p, s->module, s->name, s->arity);
        break;
    case IMPLEMENTATION:
        value = atom(p, defined ? home : s->module ? s->module : "user");
        break;
    }
    if (property_names[i].arity)
        return value ? unary(p, property_names[i].name, value) : NULL;
    return holds ? atom(p, property_names[i].name) : NULL;
}
/* SPEC with MODULE for its unbound module and HEAD for its unbound head. */
static Term *found_subject(Pl *p, Term *spec, Term *module, Term *head) {
    if (has(spec, ":", 2))
        return binary(p, ":", pl_tag(arg(spec, 0)) == VARIABLE ? module : arg(spec, 0),
                      found_subject(p, arg(spec, 1), module, head));
    return pl_tag(spec) == VARIABLE ? head : spec;
}
static void add_properties(Pl *p, Rows *rows, Term *spec, const Subject *s, unsigned i) {
    Term *whole = NULL;
    unsigned end = i < PROPERTIES ? i + 1 : ENUMERATED;
    for (i = i < PROPERTIES ? i : 0; i < end; i++) {
        Term *found = property(p, s, i);
        if (!found)
            continue;
        if (!whole) {
            Term *head = pl_named(p, s->name, s->arity);
            for (unsigned j = 0; j < s->arity; j++)
                *pl_arg_slot(head, j) = variable(p);
            whole = found_subject(p, spec, atom(p, s->module ? s->module : "user"), head);
        }
        pl_add_row(p, rows, whole, found, NULL);
    }
}
/* predicate_property/2. An unbound head or module stands for the predicates
 * that the modules define or import. */
static bool predicate_property(Pl *p, Goal *g, Term *spec, Term *prop) {
    Name module = NULL;
    bool anywhere = false;
    Term *head = spec;
    for (; has(head, ":", 2); head = arg(head, 1)) {
        Term *m = arg(head, 0);
        anywhere = pl_tag(m) == VARIABLE;
        if (!anywhere && !is_atom(m))
            return false;
        module = anywhere ? NULL : module_of(m);
    }
    bool any = pl_tag(head) == VARIABLE;
    unsigned i = PROPERTIES;
    if (pl_tag(prop) != VARIABLE)
        for (i = 0; i < PROPERTIES && !has(prop, property_names[i].name, property_names[i].arity);)
            i++;
    if ((!any && !pl_callable(head)) || (i == PROPERTIES && pl_tag(prop) != VARIABLE))
        return false;
    Rows rows = {0};
    if (!any && !anywhere) {
        Subject s = subject(p, module, pl_name(head), pl_arity(head));
        if (i < PROPERTIES) {
            Term *found = property(p, &s, i);
            return found && unify(p, prop, found);
        }
        add_properties(p, &rows, spec, &s, i);
        return pl_rows(g, rows);
    }
    for (size_t b = 0; b < PL_PRED_BUCKETS; b++)
        for (Pred *entry = p->preds[b]; entry; entry = entry->next) {
            if ((!anywhere && entry->module != module) ||
                (!any && (entry->name != pl_name(head) || entry->arity != pl_arity(head))))
                continue;
            Subject s = {entry->module, entry->name, entry->arity, pl_effective_pred(entry), false};
            if (!s.pred->defined)
                s.pred = NULL;
            if (s.pred || i == UNDEFINED)
                add_properties(p, &rows, spec, &s, i);
        }
    if (anywhere || (module && !strcmp(module, "system"))) {
        Rows builtins = {0};
        Name system = intern(p, "system");
        if (any)
            pl_builtin_rows(p, &builtins, variable(p));
        else if (pl_reserved(p, pl_name(head), pl_arity(head)))
            pl_add_row(p, &builtins, pl_indicator(p, pl_name(head), pl_arity(head)), NULL, NULL);
        for (const Row *r = builtins.first; r; r = r->next) {
            Term *name = arg(r->values[0], 0), *arity = arg(r->values[0], 1);
            Subject s = {system, pl_name(name), (unsigned)pl_i64(arity), NULL, true};
            add_properties(p, &rows, spec, &s, i);
        }
    }
    return pl_rows(g, rows);
}

/* Pin one entry link per nonempty dynamic predicate. No terms are
 * copied. On an unchanged predicate the normal postings are still
 * usable. After a write the old link and generation suffice, even
 * across an index rebuild or an assertion at the front. */
Snapshot *pl_take_snapshot(Pl *p) {
    if (p->next_snapshot == INT64_MAX) {
        pl_error(p, "resource_error", "db_snapshot", NULL);
        return NULL;
    }
    size_t count = 0;
    for (size_t i = 0; i < PL_PRED_BUCKETS; ++i)
        for (Pred *pred = p->preds[i]; pred; pred = pred->next)
            count += pred->dynamic && pred->all.first;
    Snapshot *s = pl_raw(p->heap, sizeof(*s) + count * sizeof(*s->roots));
    s->generation = p->generation;
    s->outer = p->run.snapshot;
    s->id = ++p->next_snapshot;
    s->count = 0;
    for (size_t i = 0; i < PL_PRED_BUCKETS; ++i)
        for (Pred *pred = p->preds[i]; pred; pred = pred->next)
            if (pred->dynamic && pred->all.first) {
                s->roots[s->count].pred = pred;
                s->roots[s->count++].first = pred->all.first;
            }
    return s;
}
void pl_enter_snapshot(Pl *p, Snapshot *s) {
    p->borrowed_epoch = p->clauses->epoch;
    p->run.snapshot = s;
    s->boundary = mark(p);
}

/* The snapshot numbered ID, when it can show a predicate's rows. CLAUSES
 * tells that they are inspected, not called. */
Snapshot *pl_snapshot(Pl *p, Term *id, Pred *pred, Name name, unsigned arity, bool clauses) {
    bool defined = pred && pred->defined;
    if (defined ? !pred->dynamic : pl_reserved(p, name, arity)) {
        pl_permission(p, "access", "private_procedure", pl_indicator(p, name, arity));
        return NULL;
    }
    if (clauses && !defined)
        return NULL;
    if (pl_tag(id) != INTEGER) {
        pl_type(p, "db_snapshot", id);
        return NULL;
    }
    Snapshot *s = p->run.snapshot;
    while (s && s->id != pl_i64(id))
        s = s->outer;
    if (!s)
        pl_error(p, "existence_error", "db_snapshot", id);
    return defined ? s : NULL;
}
/* The rows of a predicate that has changed since the snapshot. */
Cursor pl_snapshot_cursor(const Snapshot *s, const Pred *pred) {
    Cursor cursor = {.generation = s->generation};
    for (size_t i = 0; i < s->count; ++i)
        if (s->roots[i].pred == pred) {
            cursor.exact = s->roots[i].first;
            break;
        }
    return cursor;
}

/* Inspect only the list spine. Even a cyclic element counts as one.
 * An unknown tail and length leave one alternative for the next size. */
static bool list_length(Pl *p, Goal *g, Term *xs, Term *length) {
    if (pl_tag(length) == PL_BIGINT) {
        Term *end = pl_list_tail(xs, NULL, true);
        return *pl_big_text(length) == '-' ? pl_domain(p, "not_less_than_zero", length)
               : !end                      ? pl_type(p, "list", xs)
                                           : !pl_is_nil(p, end) &&
                                                 pl_error(p, "resource_error", "stack", NULL);
    }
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
        pl_retry(g, size + 1);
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
    PlOperation run = pl_operation(p, pl_name(t), pl_arity(t));
    if (run)
        return run(p, g, t);
    if (has(t, "$py_call", 3) || has(t, "$py_is_object", 1))
        return pl_python(p, t);
    if (has(t, "$host_service", 1)) {
        if (!pl_callable(x))
            return pl_type(p, "callable", x);
        bool ok = pl_host_builtin(p, x, PL_FILESEX | PL_RANDOM | PL_PROCESS | PL_HEAPS, found);
        if (*found)
            return ok;
        /* The service that is missing is the unknown procedure here. */
        *found = true;
        return pl_unknown(p, NULL, pl_name(x), pl_arity(x));
    }
    if (has(t, "$expand_phrase", 2))
        return pl_expand_phrase(p, x, y);
    if (has(t, "source_file", 2))
        return source_files(p, g, x, y);
    if (has(t, "clause_property", 2))
        return pl_clause_property(p, g, x, y);
    if (has(t, "$hold_names", 0)) {
        p->names.wanted = true;
        return pl_ask_collection(p);
    }
    if (has(t, "$current_atom", 1))
        return pl_current_atom(p, g);
    if (has(t, "current_arithmetic_function", 1))
        return pl_arithmetic_functions(p, g, x);
    if (has(t, "garbage_collect", 0))
        return pl_ask_collection(p);
    if (has(t, "garbage_collect_atoms", 0)) {
        p->names.swept = atomic_load_explicit(&p->symbols->entry_len, memory_order_acquire);
        return pl_ask_collection(p);
    }
    if (has(t, "garbage_collect_clauses", 0)) {
        pl_collect_clauses(p, p->borrowed_epoch);
        return true;
    }
    if (has(t, "flag", 3))
        return pl_update_flag(p, t);
    if (has(t, "table", 1) || has(t, "untable", 1))
        return pl_table_declare(p, x, has(t, "table", 1));
    if (has(t, "abolish_all_tables", 0))
        return pl_tables_clear(p);
    if (has(t, "$load_goal", 2))
        return pl_load_next(p, x, y);
    if (has(t, "$load_outcome", 2))
        return pl_load_outcome(p, x, y);
    if (has(t, "$load_terms", 2))
        return pl_load_terms(p, x, y);
    if (has(t, "$load_end", 1))
        return pl_load_end(p, x);
    if (has(t, "$load_context", 2))
        return pl_load_context(p, x, y);
    if (has(t, "$load_clauses", 1))
        return pl_load_clauses(p, x);
    if (has(t, "$load_defines", 3))
        return pl_load_defines(p, x, y, arg(t, 2));
    if (has(t, "$expansion_hooks", 3))
        return pl_load_hooks(p, x, y, arg(t, 2));
    if (has(t, "$goal_hooks", 2))
        return pl_load_hooks(p, x, NULL, y);
    if (has(t, "$goal_arguments", 4))
        return goal_arguments(p, t);
    if (has(t, "$dcg_clause", 2)) {
        Term *clause = pl_expand_dcg(p, x);
        return clause && unify(p, y, clause);
    }
    if (has(t, "$nonterminal", 3)) {
        Pred *pred = pl_lookup_procedure(p, module_of(x), pl_name(y),
                                         (unsigned)pl_i64(arg(t, 2)));
        return pred && pred->nonterminal;
    }
    if (pl_path_name(pl_name(t), pl_arity(t)))
        return pl_path_builtin(p, t, found);
    if (has(t, "length", 2))
        return list_length(p, g, x, y);
    if (has(t, "term_size", 2))
        return unify(p, y, integer(p, pl_term_size(p, x)));
    if (has(t, "char_type", 2) || has(t, "code_type", 2))
        return pl_character_type(p, g, has(t, "code_type", 2));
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
            pl_retry(g, (uint64_t)(i + 1));
        return unify(p, z, integer(p, i));
    }
    if (has(t, "term_singletons", 2))
        return pl_term_singletons(p, x, y);
    if (has(t, "numbervars", 3)) {
        p->context_arity = 4;
        if (pl_tag(y) != INTEGER)
            return pl_type(p, "integer", y);
        int64_t index = pl_i64(y);
        size_t n;
        Term **vars = pl_vars(p, x, &n);
        if (index > INT64_MAX - (int64_t)n) {
            pl_drop(vars);
            return pl_error(p, "representation_error", "max_integer", NULL);
        }
        for (size_t i = 0; i < n; ++i)
            if (vars[i]->watched) {
                pl_drop(vars);
                return pl_tag(x) == VARIABLE ? pl_instantiation(p)
                                             : pl_type(p, "free_of_attvar", x);
            }
        bool ok = true;
        for (size_t i = 0; i < n && ok; ++i)
            ok = unify(p, vars[i], unary(p, "$VAR", integer(p, index++)));
        pl_drop(vars);
        return ok && unify(p, arg(t, 2), integer(p, index));
    }
    if (has(t, "term_hash", 2)) {
        size_t n;
        pl_drop(pl_vars(p, x, &n));
        if (n)
            return true;
        ArenaMark mark = arena_mark(p->heap);
        Atom *image = pl_capture_term(p, x, p->heap);
        if (!image)
            pl_exhausted();
        uint32_t hash = term_graph_variant_hash(image, p->lists, atom_hash);
        arena_reset(p->heap, mark);
        return unify(p, y, integer(p, hash & 0xffffff));
    }
    if (has(t, "predicate_property", 2))
        return predicate_property(p, g, x, y);
    if (pl_global_name(pl_name(t), pl_arity(t)))
        return pl_global_builtin(p, t, g);
    if (host_op(p, pl_name(t), pl_arity(t)))
        return pl_host_builtin(p, t, p->libraries, found);
    return swi_terms(p, t, found);
}
