#include "activation.h"
#include <strings.h>
#ifdef __GLIBC__
#include <malloc.h>
#endif

/* The signatures of a file that has no table of its own. A table ends with an
 * entry without a name. */
static const PlSignature builtin_globals[] = {{"b_setval", 2, PL_COMMAND},  {"b_getval", 2, PL_COMMAND},
                                              {"nb_delete", 1, PL_COMMAND},  {"nb_setarg", 3, PL_ASSIGNS},
                                              {"setarg", 3, PL_ASSIGNS},     {"nb_linkarg", 3, PL_ASSIGNS},
                                              {"$global", 1, PL_ANSWERS, .holds = pl_global_names},
                                              {"nb_current", 2, PL_ANSWERS}, {"nb_getval", 2, PL_COMMAND},
                                              {"nb_setval", 2, PL_COMMAND},  {"nb_linkval", 2, PL_COMMAND},
                                              {0}};
static bool goal_at(Pl *, Goal *, Term *);
static bool call_at(Pl *, const PlCall *);
static bool strip_qualifiers(Pl *, const PlCall *);
static bool count_message(Pl *, const PlCall *);
static bool collect(Pl *, const PlCall *);
static bool trim_heap(Pl *, const PlCall *);
static bool collect_clauses(Pl *, const PlCall *);
static bool stop_collector(Pl *p, const PlCall *call) {
    (void)call;
    pl_stop_collector(p);
    return true;
}
static bool nth_clause(Pl *, const PlCall *);
static bool observe_clause(Pl *, const PlCall *);
static bool trace_mode(Pl *p, const PlCall *call) {
    bool *mode = p->run.profiled              ? &p->run.traced
                 : pl_within_exception_hook(p) ? &p->run.traces_after
                                               : &p->run.tracing;
    bool previous = *mode;
    if (!meet(p, call->args[0], pl_symbol_atom(p, previous ? "true" : "false")) ||
        !pl_switch(p, pl_value(p, call->args[1]), mode))
        return false;
    if ((p->runtime_topics & PL_LOG_TRACE) && previous != *mode)
        fprintf(p->err, "%% msg_trace: tracing %s\n", *mode ? "on" : "off");
    return true;
}
/* The language debugger and library(debug) have their own settings.
 * These names describe checks and messages of this runtime. */
static bool runtime_topic(Pl *p, const PlCall *call) {
    static const struct { Name name; unsigned bit; } topics[] = {
        {"chk_secure", PL_CHECK_CONTROL}, {"msg_agc", PL_LOG_ATOMS},
        {"msg_thread", PL_LOG_THREADS}, {"msg_trace", PL_LOG_TRACE}
    };
    Name topic = pl_system_text(p, call->args[0], 0, "string");
    if (!topic)
        return false;
    size_t n = strlen(topic);
    bool prefix = n && topic[n-1] == '*';
    unsigned bits = 0;
    for (size_t i = 0; i < sizeof(topics) / sizeof(*topics); ++i)
        if (prefix ? !strncasecmp(topic, topics[i].name, n-1) : !strcasecmp(topic, topics[i].name))
            bits |= topics[i].bit;
    if (!bits)
        return pl_atom_domain(p, "debug_topic", call->args[0]);
    if (call->signature->variant) {
        if ((bits & PL_CHECK_CONTROL) && !pl_check_control(p))
            return false;
        p->runtime_topics |= bits;
    } else
        p->runtime_topics &= ~bits;
    return true;
}
static bool trace_mask(Pl *p, const PlCall *call) {
    int *mask = call->signature->variant ? &p->trace.leash : &p->trace.visible;
    int64_t bits;
    if (!meet(p, call->args[0], pl_integer_atom(p, *mask)) ||
        !pl_system_int(p, call->args[1], &bits))
        return false;
    *mask = (int)bits;
    return true;
}
static bool skip_level(Pl *p, const PlCall *call) {
    PlTraceSettings *t = &p->trace;
    Atom *old = t->skip == PL_SKIP_NONE ? pl_symbol_atom(p, "very_deep")
                : t->skip == PL_SKIP_REDO ? pl_symbol_atom(p, "redo_in_skip")
                                         : pl_size_atom(p, t->level);
    if (!meet(p, call->args[0], old))
        return false;
    Atom *next = pl_value(p, call->args[1]);
    if (pl_has(next, "very_deep", 0))
        t->skip = PL_SKIP_NONE;
    else if (pl_has(next, "redo_in_skip", 0))
        t->skip = PL_SKIP_REDO;
    else {
        size_t n;
        if (!pl_size_argument(p, next, &n))
            return false;
        t->level = n;
        t->skip = PL_SKIP_BELOW;
    }
    return true;
}
static bool redefine(Pl *, const PlCall *);
static bool predicate_attribute(Pl *, const PlCall *);
static bool source_files(Pl *, const PlCall *);
static bool goal_arguments(Pl *, const PlCall *);
static bool nonterminal(Pl *, const PlCall *);
static bool predicate_property(Pl *, const PlCall *);
/* What a collection does besides. */
/* '$unwound' as the recovery of a catch: a ball unwind(_) goes no further. */
static bool unwound(Pl *p, const PlCall *call) {
    (void)p, (void)call;
    return true;
}
enum { TERMS, NAMES, HELD_NAMES, SYSTEM_MEMORY };
static const PlSignature extra[] = {
    {"atomics_to_string", 2, PL_COMMAND, .holds = pl_text_join, .variant = PL_STRINGS},
    {"atomics_to_string", 3, PL_COMMAND, .holds = pl_text_join, .variant = PL_STRINGS},
    {"term_size", 2, PL_COMMAND, .holds = pl_term_cells},
    {"size_abstract_term", 3, PL_COMMAND, .holds = pl_abstract_term},
    {"$term_graph", 2, PL_COMMAND, .holds = pl_term_graph},
    {"$term_digest", 2, PL_COMMAND, .holds = pl_term_digest},
    {"$redirect", 3, PL_COMMAND, .holds = pl_redirect},
    {"$end", 1, PL_PAUSES, .holds = pl_end},
    {"$ending", 0, PL_COMMAND, .holds = pl_ending},
    {"memberchk", 2, PL_PAUSES, .holds = pl_memberchk},
    {"$own_clauses", 1, PL_PAUSES, .holds = pl_own_clauses, .named = 1},
    {"tnot", 1, PL_PAUSES, .holds = pl_own_clauses, .named = 1, .variant = 1},
    {"$watch", 3, PL_COMMAND, .holds = pl_watch},
    {"$take_out", 1, PL_COMMAND, .holds = pl_take_out},
    {"$unwound", 0, PL_COMMAND, .holds = unwound},
    {"$undo", 1, PL_COMMAND, .holds = pl_register_undo},
    {"undo", 1, PL_COMMAND, .holds = pl_register_undo, .named = 1},
    {"call_with_inference_limit", 3, PL_PAUSES, .holds = pl_inference_limit, .named = 1},
    {"call_with_depth_limit", 3, PL_PAUSES, .holds = pl_depth_limit, .named = 1},
    {"$with_time_limit", 3, PL_PAUSES, .holds = pl_time_limit},
    {"$index_library", 3, PL_COMMAND, .holds = pl_index_library},
    {"$declared_files", 1, PL_COMMAND, .holds = pl_declared_files},
    {"$forget_index", 0, PL_COMMAND, .holds = pl_forget_index},
    {"$in_library", 3, PL_ANSWERS, .holds = pl_in_library},
    {"$find_library", 5, PL_PAUSES, .holds = pl_find_library},
    {"term_singletons", 2, PL_COMMAND, .holds = pl_term_singletons},
    {"compound_name_arguments", 3, PL_COMMAND, .holds = pl_compound_arguments},
    {"compound_name_arity", 3, PL_COMMAND, .holds = pl_compound_arity},
    {"plus", 3, PL_COMMAND, .holds = pl_plus},
    {"succ", 2, PL_COMMAND, .holds = pl_succ},
    {"between", 3, PL_ANSWERS, .holds = pl_between},
    {"msort", 2},
    {"findall", 4},
    {"$fold", 4},
    {"duplicate_term", 2},
    {"not", 1},
    {"ignore", 1},
    {"assert", 1},
    {"assert", 2},
    {"nth_clause", 3, PL_ANSWERS, .holds = nth_clause, .caller = true},
    {"redefine_system_predicate", 1, PL_COMMAND, .holds = redefine, .named = 1},
    {"$fast_record", 2, PL_COMMAND, .holds = pl_fast_record},
    {"$fast_recorded", 2, PL_COMMAND, .holds = pl_fast_record, .variant = 1},
    {"fast_term_serialized", 2, PL_COMMAND},
    {"fast_read", 2, PL_COMMAND},
    {"fast_write", 2, PL_COMMAND},
    {"term_hash", 2, PL_COMMAND, .holds = pl_term_hash},
    {"term_hash", 4, PL_COMMAND, .holds = pl_term_hash},
    {"numbervars", 3, PL_COMMAND, .holds = pl_number_variables},
    {":", 2},
    {"format", 1},
    {"with_output_to", 2},
    {"format", 2},
    {"format", 3},
    {"print", 1},
    {"print", 2},
    {"write_length", 3, PL_COMMAND},
    {"flag", 3, PL_COMMAND, .holds = pl_flag},
    {"put_attr", 3, PL_SUSPENDS},
    {"get_attr", 3, PL_ATTRIBUTES},
    {"del_attr", 2, PL_SUSPENDS},
    {"del_attrs", 1, PL_ATTRIBUTES},
    {"attvar", 1, PL_ATTRIBUTES},
    {"copy_term_nat", 2, PL_ATTRIBUTES},
    {"$copy_selected", 3, PL_COMMAND, .holds = pl_copy_selected},
    {"unifiable", 3},
    {"same_term", 2},
    {"copy_term", 3, PL_ATTRIBUTES},
    {"frozen", 2, PL_ATTRIBUTES},
    {"garbage_collect", 0, PL_PAUSES, .holds = collect, .variant = TERMS},
    {"garbage_collect_atoms", 0, PL_PAUSES, .holds = collect, .variant = NAMES},
    {"$stop_collector", 0, PL_COMMAND, .holds = stop_collector},
    {"trim_stacks", 0, PL_PAUSES, .holds = collect, .variant = SYSTEM_MEMORY},
    {"$count_message", 1, PL_COMMAND, .holds = count_message},
    {"$hold_names", 0, PL_PAUSES, .holds = collect, .variant = HELD_NAMES},
    {"$current_atom", 1, PL_ANSWERS, .holds = pl_current_atom},
    {"$current_functor", 2, PL_ANSWERS, .holds = pl_current_functor},
    {"$current_flag", 1, PL_ANSWERS, .holds = pl_flag_keys},
    {"$push_flag", 2, PL_PAUSES, .holds = pl_push_flag},
    {"$remove_flag", 1, PL_COMMAND, .holds = pl_remove_flag},
    {"$current_prolog_flag", 5, PL_ANSWERS, .holds = pl_current_flags},
    {"trim_heap", 0, PL_COMMAND, .holds = trim_heap},
    {"current_arithmetic_function", 1, PL_ANSWERS, .holds = pl_arithmetic_functions},
    {"garbage_collect_clauses", 0, PL_PAUSES, .holds = collect_clauses},
    {"source_file", 2, PL_ANSWERS, .holds = source_files, .named = 1},
    {"term_attvars", 2, PL_ATTRIBUTES},
    {"freeze", 2, PL_SUSPENDS},
    {"dif", 2, PL_SUSPENDS},
    {"shift", 1, PL_SUSPENDS},
    {"shift_for_copy", 1, PL_SUSPENDS},
    {"$commit", 2, PL_SUSPENDS},
    {"deterministic", 1, PL_PAUSES, .holds = pl_frame_operation},
    {"prolog_current_frame", 1, PL_PAUSES, .holds = pl_frame_operation},
    {"$frame_chain", 4, PL_PAUSES, .holds = pl_frame_operation},
    {"prolog_frame_attribute", 3, PL_PAUSES, .holds = pl_frame_operation, .caller = true},
    {"prolog_current_choice", 1, PL_PAUSES, .holds = pl_choice_operation},
    {"prolog_cut_to", 1, PL_PAUSES, .holds = pl_choice_operation},
    {"prolog_choice_attribute", 3, PL_PAUSES, .holds = pl_choice_operation},
    {"$looks_ahead", 0, PL_COMMAND, .holds = pl_look_ahead},
    {"$tables", 3, PL_COMMAND, .holds = pl_table_list},
    {"$collect_tables", 1, PL_COMMAND, .holds = pl_collect_tables},
    {"$invalid_tables", 3, PL_COMMAND, .holds = pl_table_list, .variant = 1},
    {"$incremental_calls", 3, PL_COMMAND, .holds = pl_table_list, .variant = 2},
    {"$dependency_nodes", 3, PL_COMMAND, .holds = pl_table_list, .variant = 3},
    {"$growing_tables", 3, PL_COMMAND, .holds = pl_table_list, .variant = 4},
    {"$table_inputs", 3, PL_COMMAND, .holds = pl_table_inputs},
    {"$table_readers", 2, PL_COMMAND, .holds = pl_table_readers},
    {"$condition_count", 1, PL_COMMAND, .holds = pl_read_conditions},
    {"$conditions", 3, PL_COMMAND, .holds = pl_read_conditions, .variant = 1},
    {"$answer_condition", 4, PL_ANSWERS, .holds = pl_answer_condition},
    {"$answer_condition", 5, PL_ANSWERS, .holds = pl_answer_condition},
    {"$table_additions", 3, PL_COMMAND, .holds = pl_answer_condition, .variant = 1},
    {"$table_details", 6, PL_COMMAND, .holds = pl_table_details},
    {"$table_counts", 2, PL_COMMAND, .holds = pl_table_details, .variant = 1},
    {"$invalidate_table", 1, PL_COMMAND, .holds = pl_table_invalidate},
    {"$table_variant", 3, PL_COMMAND, .holds = pl_table_variant},
    {"$table_descriptor", 3, PL_COMMAND, .holds = pl_table_descriptor},
    {"$table_calls", 2, PL_COMMAND, .holds = pl_table_calls},
    {"$cut_unfinished", 0, PL_COMMAND, .holds = pl_cut_unfinished},
    {"$wait_again", 1, PL_COMMAND, .holds = pl_change_waits},
    {"$wait_no_more", 1, PL_COMMAND, .holds = pl_change_waits, .variant = 1},
    {"$table_handle", 1, PL_COMMAND, .holds = pl_table_handle},
    {"$table_entry", 3, PL_PAUSES, .holds = pl_table_entry},
    {"$table_clauses", 2, PL_PAUSES, .holds = pl_table_entry},
    {"$abolish_table", 1, PL_COMMAND, .holds = pl_table_abolish},
    {"$dif", 2, PL_SUSPENDS},
    {"$constrain", 1, PL_SUSPENDS},
    {"$consider", 1, PL_SUSPENDS},
    {"$distinct", 2, PL_SUSPENDS},
    {"$table", 2, PL_SUSPENDS},
    {"$tell", 2, PL_SUSPENDS},
    {"$in", 2, PL_SUSPENDS},
    {"$ins", 2, PL_SUSPENDS},
    {"$propagation", 1, PL_SUSPENDS},
    {"$later", 1, PL_SUSPENDS},
    {"$fd_set", 2, PL_COMMAND, .holds = pl_ask_set},
    {"$fd_ends", 3, PL_COMMAND, .holds = pl_ask_set, .variant = 1},
    {"$fd_size", 2, PL_COMMAND, .holds = pl_ask_set, .variant = 2},
    {"$fd_known", 1, PL_COMMAND, .holds = pl_ask_known},
    {"$fd_verdict", 3, PL_COMMAND, .holds = pl_ask_verdict},
    {"$fd_degree", 2, PL_COMMAND, .holds = pl_ask_degree},
    {"$fd_select", 4, PL_COMMAND, .holds = pl_ask_selected},
    {"$fd_queued", 1, PL_COMMAND, .holds = pl_ask_queued},
    {"$distinct_domains", 3, PL_COMMAND, .holds = pl_distinct_domains},
    {"$notify", 2, PL_SUSPENDS},
    {"$suspend", 2, PL_SUSPENDS},
    {"$waiting", 2, PL_ATTRIBUTES},
    {"$residue_mark", 1, PL_SUSPENDS},
    {"$residue_variables", 2, PL_SUSPENDS},
    {"$concurrent_and", 3},
    {"$interleave", 2},
    {"$expand_phrase", 2, PL_COMMAND},
    {"ensure_loaded", 1},
    {"load_files", 1},
    {"load_files", 2},
    {"writeln", 1},
    {"writeln", 2},
    {"use_module", 1},
    {"use_module", 2},
    {"consult", 1},
    {"autoload", 1},
    {"autoload", 2},
    {"[|]", 2},
    {"forall", 2},
    {"transaction", 1},
    {"transaction", 2},
    {"transaction", 3},
    {"transaction_updates", 1, PL_COMMAND, .holds = pl_transaction_updates},
    {"current_transaction", 1},
    {"snapshot", 1},
    {"with_mutex", 2},
    {"call_cleanup", 2},
    {"setup_call_cleanup", 3},
    {"setup_call_catcher_cleanup", 4},
    {"dynamic", 1, PL_COMMAND, .holds = pl_declare, .named = 1},
    {"multifile", 1, PL_COMMAND, .holds = pl_declare, .named = 1},
    {"discontiguous", 1, PL_COMMAND, .holds = pl_declare, .named = 1},
    {"non_terminal", 1, PL_COMMAND, .holds = pl_declare, .named = 1},
    {"thread_local", 1, PL_COMMAND, .holds = pl_declare, .named = 1},
    {"public", 1, PL_COMMAND, .holds = pl_declare, .named = 1},
    {"volatile", 1, PL_COMMAND, .holds = pl_declare, .named = 1},
    {"noprofile", 1, PL_COMMAND, .holds = pl_declare, .named = 1},
    {"det", 1, PL_COMMAND, .holds = pl_declare, .named = 1},
    {"module_transparent", 1, PL_COMMAND, .holds = pl_declare, .named = 1},
    {"$hide", 1, PL_COMMAND, .holds = pl_declare, .named = 1},
    {"$clausable", 1, PL_COMMAND, .holds = pl_declare, .named = 1},
    {"$notransact", 1, PL_COMMAND, .holds = pl_declare, .named = 1},
    {"meta_predicate", 1, PL_COMMAND, .holds = pl_declare_meta, .named = 1},
    {"mode", 1, PL_COMMAND, .holds = pl_declare_mode, .caller = true},
    {"initialization", 1, PL_COMMAND, pl_initialization, .named = 1},
    {"$initialization", 2, PL_COMMAND, pl_initialization, .named = 1},
    {"current_module", 1, PL_ANSWERS, .holds = pl_current_module},
    {"module_property", 2, PL_ANSWERS, .holds = pl_module_property},
    {"set_module", 1, PL_COMMAND, .holds = pl_set_module, .named = 1},
    {"import_module", 2, PL_ANSWERS, .holds = pl_import_modules},
    {"add_import_module", 3, PL_COMMAND, .holds = pl_add_import_module},
    {"delete_import_module", 2, PL_COMMAND, .holds = pl_delete_import_module},
    {"export", 1, PL_COMMAND, .holds = pl_export, .named = 1},
    {"import", 1, PL_PAUSES, .holds = pl_import, .caller = true},
    {"context_module", 1, PL_COMMAND, .holds = pl_context_module, .caller = true},
    {"strip_module", 3, PL_COMMAND, .holds = strip_qualifiers, .caller = true},
    {"module", 1, PL_PAUSES, .holds = pl_source_modules, .variant = PL_TYPEIN | PL_NEW_MODULE},
    {"$empty_module", 1, PL_PAUSES, .holds = pl_empty_module},
    {"$set_source_module", 1, PL_COMMAND, .holds = pl_source_modules, .variant = PL_NEW_MODULE},
    {"$set_source_module", 2, PL_COMMAND, .holds = pl_source_modules, .variant = PL_NEW_MODULE},
    {"$current_source_module", 1, PL_COMMAND, .holds = pl_source_modules},
    {"$current_typein_module", 1, PL_COMMAND, .holds = pl_source_modules, .variant = PL_TYPEIN},
    {"$goal_at", 3, PL_COMMAND, goal_at},
    {"$call_at", 2, PL_PAUSES, .holds = call_at},
    {"$static", 1, PL_COMMAND, .holds = pl_make_static},
    {"reexport", 1},
    {"reexport", 2},
    {"table", 1, PL_COMMAND, .holds = pl_table, .named = 1, .variant = true},
    {"untable", 1, PL_COMMAND, .holds = pl_table, .named = 1},
    {"abolish_all_tables", 0, PL_COMMAND, .holds = pl_table},
    {"clause", 3},
    {"$clause", 4},
    {"clause_property", 2, PL_ANSWERS, .holds = pl_clause_property},
    {"$clause_neck", 2, PL_COMMAND, .holds = pl_clause_neck},
    {"$observe_clause", 2, PL_COMMAND, .holds = observe_clause},
    {"$trace_mode", 2, PL_COMMAND, .holds = trace_mode},
    {"prolog_debug", 1, PL_COMMAND, .holds = runtime_topic, .variant = 1},
    {"prolog_nodebug", 1, PL_COMMAND, .holds = runtime_topic},
    {"$leash", 2, PL_COMMAND, .holds = trace_mask, .variant = 1},
    {"$visible", 2, PL_COMMAND, .holds = trace_mask},
    {"prolog_skip_level", 2, PL_COMMAND, .holds = skip_level},
    {"asserta", 2},
    {"assertz", 2},
    {"erase", 1},
    {"predicate_property", 2, PL_ANSWERS, .holds = predicate_property, .named = 1},
    {"db_snapshot", 1, PL_COMMAND, .holds = pl_open_view},
    {"db_snapshot_close", 1, PL_COMMAND, .holds = pl_close_view},
    {"$snapshot_handle", 1, PL_COMMAND, .holds = pl_view_handle},
    {"$snapshot_handles", 1, PL_ANSWERS, .holds = pl_view_handles},
    {"$db_snapshot_scope", 1, PL_COMMAND, .holds = pl_unscoped_view},
    {"$db_snapshot_goal", 2, PL_PAUSES, .holds = pl_prepare_view},
    {"$set_predicate_attribute", 3, PL_COMMAND, .holds = predicate_attribute, .named = 1},
    {"db_snapshot_scope", 2},
    {"db_snapshot_call", 2, .named = 2},
    {"db_snapshot_clause", 3, .named = 2},
    {"is_list", 1},
    {"string", 1},
    {"rational", 1},
    {"string_codes", 2, PL_COMMAND, .holds = pl_text_items, .variant = PL_STRINGS | PL_CODES},
    {"string_chars", 2, PL_COMMAND, .holds = pl_text_items, .variant = PL_STRINGS},
    {"atom_string", 2, PL_COMMAND, .holds = pl_same_text},
    {"atom_number", 2, PL_COMMAND, .holds = pl_atom_number},
    {"number_string", 2, PL_COMMAND, .holds = pl_string_number},
    {"name", 2, PL_COMMAND, .holds = pl_name_codes},
    {"text_to_string", 2, PL_COMMAND, .holds = pl_text_to_string},
    {"string_code", 3, PL_ANSWERS, .holds = pl_string_code},
    {"get_string_code", 3, PL_COMMAND, .holds = pl_string_code, .variant = PL_INSIDE},
    {"$load_goal", 2, PL_COMMAND},
    {"$load_outcome", 2, PL_COMMAND},
    {"$load_terms", 3, PL_COMMAND},
    {"$load_end", 1, PL_COMMAND},
    {"$load_from", 2, PL_COMMAND, .holds = pl_load_from},
    {"$quick_from", 4, PL_COMMAND, .holds = pl_quick_from},
    {"$quick_to", 2, PL_COMMAND, .holds = pl_quick_from},
    {"compiling", 0, PL_COMMAND, .holds = pl_compiling},
    {"$load_context", 2, PL_COMMAND},
    {"$load_clauses", 1, PL_COMMAND},
    {"$load_defines", 3, PL_COMMAND},
    {"$expansion_hooks", 3, PL_COMMAND},
    {"$goal_hooks", 2, PL_COMMAND},
    {"$goal_arguments", 4, PL_COMMAND, .holds = goal_arguments},
    {"$dcg_clause", 2, PL_COMMAND},
    {"$nonterminal", 3, PL_COMMAND, .holds = nonterminal},
    {"atomic_list_concat", 2, PL_COMMAND, .holds = pl_text_join},
    {"cyclic_term", 1},
    {"*->", 2},
    {"$", 0},
    {"$", 1},
    {"length", 2, PL_ANSWERS, .holds = pl_length},
    {"$length", 3, PL_ANSWERS, .holds = pl_length},
    {"variant_hash", 2},
    {"=@=", 2},
    {"\\=@=", 2},
    {"string_length", 2, PL_COMMAND, .holds = pl_text_length},
    {"upcase_atom", 2, PL_COMMAND, .holds = pl_text_case, .variant = PL_CAPITALS},
    {"downcase_atom", 2, PL_COMMAND, .holds = pl_text_case},
    {"string_upper", 2, PL_COMMAND, .holds = pl_text_case, .variant = PL_STRINGS | PL_CAPITALS},
    {"string_lower", 2, PL_COMMAND, .holds = pl_text_case, .variant = PL_STRINGS},
    {"char_type", 2, PL_ANSWERS, .holds = pl_character_type},
    {"code_type", 2, PL_ANSWERS, .holds = pl_character_type, .variant = PL_CODES},
    {"$text", 4, PL_COMMAND, .holds = pl_text_argument},
    {"$code_prefix", 4, PL_COMMAND, .holds = pl_code_prefix},
    {"$write_term", 4, PL_COMMAND},
    {"string_concat", 3, PL_ANSWERS, .holds = pl_text_concat, .variant = PL_STRINGS},
    {"atomic_concat", 3, PL_COMMAND, .holds = pl_text_concat, .variant = PL_JOINS},
    {"string_to_atom", 2, PL_COMMAND, .holds = pl_same_text, .variant = PL_REVERSED},
    {"create_prolog_flag", 3, PL_PAUSES, .holds = pl_create_flag},
    {"sub_string", 5, PL_ANSWERS, .holds = pl_text_slice, .variant = PL_STRINGS},
    {"sub_atom_icasechk", 3, PL_COMMAND, .holds = pl_text_place},
    {"split_string", 4, PL_COMMAND, .holds = pl_split_string},
    {"atomic_list_concat", 3, PL_COMMAND, .holds = pl_text_join},
    {0}};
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
    {"writeq", 1}, {"writeq", 2}, {0}};
static const PlSignature *entry(const PlSignature *s, Name name, unsigned arity) {
    for (; s->name; ++s)
        if (s->arity == arity && !strcmp(s->name, name))
            return s;
    return NULL;
}

/* A running goal can load another unit with these operations. */
bool pl_load_operation(Name name, unsigned arity) {
    return (arity == 1 && (!strcmp(name, "ensure_loaded") || !strcmp(name, "consult") ||
                           !strcmp(name, "use_module") || !strcmp(name, "load_files") ||
                           !strcmp(name, "reexport") || !strcmp(name, "autoload"))) ||
           (arity == 2 && (!strcmp(name, "use_module") || !strcmp(name, "load_files") ||
                           !strcmp(name, "reexport") || !strcmp(name, "[|]") ||
                           !strcmp(name, "autoload")));
}
bool pl_global_name(Name name, unsigned arity) {
    return (*name == 'n' || *name == 'b' || *name == 's' || *name == '$') &&
           entry(builtin_globals, name, arity);
}
/* A signature has the number of its table and that of its place in it, both from
 * 1 on. The last table has only names. */
static const PlSignature *const tables[] = {extra, builtin_globals, pl_file_operations,
                                            pl_time_operations, pl_host_operations,
                                            pl_locale_operations, pl_python_operations,
                                            pl_source_operations, pl_stream_operations,
                                            pl_text_stream_operations, pl_reading_operations,
                                            pl_terminal_operations,
                                            pl_signal_operations, pl_queue_operations,
                                            pl_task_operations, pl_mutex_operations,
                                            pl_handle_operations, pl_profile_operations, pl_watch_operations, iso_flagged};
enum { TABLES = sizeof(tables) / sizeof(*tables) - 1, PLACES = 1 << 16 };
const PlSignature *pl_swi_signature(uint32_t number) {
    return &tables[number / PLACES - 1][number % PLACES - 1];
}
/* The signature after the one with this NUMBER, which can be 0. */
static const PlSignature *next(uint32_t *number, uint32_t first, uint32_t last) {
    uint32_t table = *number / PLACES, place = *number % PLACES;
    for (table = table ? table : first; table <= last; ++table, place = 0)
        if (tables[table - 1][place].name) {
            *number = table * PLACES + place + 1;
            return &tables[table - 1][place];
        }
    return NULL;
}
const PlSignature *pl_swi_next(uint32_t *number) {
    return next(number, 1, TABLES);
}
const PlSignature *pl_swi_flagged(uint32_t *number) {
    return next(number, TABLES + 1, TABLES + 1);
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

/* strip_module/3 stops at a non-atom qualifier. Only a cycle on
 * the chain being stripped is an error. The payload can be cyclic. */
static bool strip_qualifiers(Pl *p, const PlCall *call) {
    PlQualified q = pl_qualified(call->args[0]);
    Atom *module = NULL;
    for (Atom *next; (next = pl_next_module(p, &q));) {
        if (next->kind != ATOM_SYMBOL) {
            q.value = q.pair;
            break;
        }
        module = next;
    }
    if (pl_has(q.value, ":", 2) && pl_part(p, q.value, 0)->kind == ATOM_SYMBOL)
        return pl_atom_type(p, "acyclic_term", q.value);
    return meet(p, call->args[1], module ? module : pl_module_atom(p, call->module)) &&
           meet(p, call->args[2], q.value);
}

static bool transaction_name(Name name, unsigned arity) {
    return (arity == 1 && (!strcmp(name, "transaction") || !strcmp(name, "snapshot"))) ||
           (arity == 2 && !strcmp(name, "transaction"));
}

bool pl_check_transaction_options(Pl *p, Atom *list, bool *bulk) {
    PlListWalk walk = pl_walk_list(list);
    Atom *option;
    Name name;
    for (Atom *v; (v = pl_next_option(p, &walk, &option, &name));)
        if (!strcmp(name, "bulk") && !pl_switch(p, v, bulk))
            return false;
    return !p->error;
}

PlModuleUse pl_module_use(Pl *p, Name name, unsigned arity) {
#define IS(text, n) (arity == (n) && !strcmp(name, text))
    if (IS("transaction", 3))
        return (PlModuleUse){.named = 3};
    if (IS("clause", 3) || IS("$clause", 4) || IS("write_term", 2) || IS("write_term", 3))
        return (PlModuleUse){.caller = true};
    if (IS("freeze", 2) || IS("format", 2) || IS("format", 3))
        /* The arguments of a format can hold goals. */
        return (PlModuleUse){0, 1u << (arity - 1)};
    /* A partial application can have the same spelling and arity as
     * a protected built-in. Only its eventual arity selects a predicate. */
    if ((arity > 1 && !strcmp(name, "call")) || transaction_name(name, arity) ||
        pl_clause_operation(p, name, arity) || pl_phrase_call(p, name, arity))
        return (PlModuleUse){0, 1};
    if (pl_load_operation(name, arity))
        return (PlModuleUse){0, *name == '[' ? 3 : 1};
    const PlSignature *s = pl_signature(p, name, arity);
    if (s && (s->named || s->caller))
        return (PlModuleUse){.named = s->named, .caller = s->caller};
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
    if (!pl_uses_module(use))
        return t;
    if (use.caller)
        return binary(p, ":", atom(p, module), t);
    Term *result = pl_named(p, pl_name(t), pl_arity(t));
    for (unsigned i = 0; i < pl_arity(t); ++i) {
        Term *child = raw_arg(t, i);
        if ((use.named >> i & 1) && !has(deref(child), ":", 2))
            child = binary(p, ":", atom(p, module), child);
        else if ((use.goals >> i & 1) && !(child = pl_map_goals(p, child, qualified, &module, false)))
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
    return module ? pl_map_goals(p, body, qualified, &module, false) : body;
}

/* A source belongs to an occurrence. Assertions in the same predicate
 * have no source file. Project distinct live files for each indicator
 * before exposing the first answer, including multifile definitions. */
static bool source_files(Pl *p, const PlCall *call) {
    Atom *head = pl_value(p, call->args[0]), *file = pl_value(p, call->args[1]);
    Atom *qualifier = pl_has(head, ":", 2) ? pl_part(p, head, 0) : NULL;
    if (qualifier)
        head = pl_part(p, head, 1);
    unsigned arity = 0;
    Name name = pl_called(p, head, &arity);
    if (!name && head->kind != ATOM_VAR)
        return pl_atom_type(p, "callable", head);
    if (!name && file->kind != ATOM_VAR && file->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", file);
    PlAnswers found = {0};
    PlMade made = {0};
    for (Pred *pred = p->predicates.first; pred; pred = pred->later) {
        Name module = pred->module ? pred->module : "user";
        if ((!qualifier && pred->module) ||
            (qualifier && qualifier->kind != ATOM_VAR && !pl_has(qualifier, module, 0)) ||
            (name && (pred->name != name || pred->arity != arity)))
            continue;
        ArenaMark m = arena_mark(&p->scratch);
        PlMap seen = {0};
        for (Link *link = pred->all.first; link; link = link->next) {
            Clause *c = link->clause;
            if (!c->source || c->died != UINT64_MAX ||
                (file->kind != ATOM_VAR && !pl_has(file, c->source->file, 0)) ||
                pl_lookup(&seen, c->source->file))
                continue;
            pl_remember(p, &seen, c->source->file, c);
            Atom *skeleton = pl_general(p, pred->name, pred->arity, &made);
            if (qualifier)
                skeleton = pl_term(p, ":", pl_symbol_atom(p, module), skeleton);
            pl_answer(p, call, &found, skeleton, pl_symbol_atom(p, c->source->file), NULL);
        }
        arena_reset(&p->scratch, m);
    }
    return pl_answers(p, call, &found);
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
    {"setup_call_cleanup", "000"}, {"sig_atomic", "0"}, {"sig_block", ":"},
    {"sig_unblock", ":"}, {"snapshot", "0"}, {"source_file", ":?"},
    {"table", ":"}, {"thread_create", "0-"}, {"thread_create", "0?+"}, {"thread_idle", "0+"},
    {"thread_local", ":"}, {"thread_signal", "+0"}, {"thread_update", "0:"},
    {"thread_wait", "0:"}, {"tnot", "0"}, {"transaction", "0"}, {"transaction", "00+"},
    {"undo", "0"}, {"untable", ":"}, {"use_module", ":"}, {"use_module", ":+"},
    {"volatile", ":"}, {"with_mutex", "+0"}, {"with_output_to", "+0"}, {"with_tty_raw", "0"}};
/* NULL for a predicate that does not say it. */
Name pl_argument_uses(Pl *p, const Pred *pred, Name name, unsigned arity) {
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
static Atom *use(Pl *p, char c) {
    char name[] = {c, 0};
    return c >= '0' && c <= '9' ? pl_integer_atom(p, c - '0')
                                : pl_symbol_atom(p, c == '/' ? "//" : name);
}
static Name module_of(Term *name) {
    return has(name, "user", 0) ? NULL : pl_name(name);
}
/* The predicate that Module sees under this name, for the first three
 * arguments of a CALL. */
static Pred *seen_from(Pl *p, const PlCall *call, Name *name, unsigned *arity) {
    const Atom *module = pl_scan_resolve(p, call->args[0]);
    *name = pl_symbol_spelling(p, atom_symbol_current_id(pl_scan_resolve(p, call->args[1])));
    *arity = (unsigned)pl_scan_resolve(p, call->args[2])->ground.ival;
    return pl_lookup_procedure(p, pl_module_name(p, module), *name, *arity);
}
/* '$goal_arguments'(+Module, +Name, +Arity, -Uses) for a predicate that has
 * goals as arguments. */
static bool goal_arguments(Pl *p, const PlCall *call) {
    Name name;
    unsigned arity;
    const Pred *pred = seen_from(p, call, &name, &arity);
    /* A forward declaration already guides expansion, although
     * reflection must wait for the first clause. */
    Name uses = pred && pred->uses ? pred->uses : pl_argument_uses(p, pred, name, arity);
    if (!uses || !strpbrk(uses, "0123456789^"))
        return false;
    Atom **items = pl_raw(&p->scratch, arity * sizeof(*items));
    for (unsigned i = 0; i < arity; ++i)
        items[i] = use(p, uses[i]);
    return meet(p, call->args[3], pl_atom_list(p, items, arity, NULL));
}
/* '$nonterminal'(+Module, +Name, +Arity) */
static bool nonterminal(Pl *p, const PlCall *call) {
    Name name;
    unsigned arity;
    const Pred *pred = seen_from(p, call, &name, &arity);
    return pred && pred->nonterminal;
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
        bool own = pl_next_meta_argument(pred, i) == i && !has(deref(x), ":", 2);
        *pl_arg_slot(call, i) = own ? binary(p, ":", atom(p, module), x) : x;
    }
    Term *qualified = binary(p, ":", atom(p, lookup ? lookup : "user"), call);
    return pred->marks & PL_TRANSPARENT ? binary(p, "$call_at", qualified, atom(p, module))
                                        : qualified;
}
/* The called module still selects the clause. Its context argument
 * accompanies just that entry, including on retry after suspension. */
static bool call_at(Pl *p, const PlCall *call) {
    Atom *goal = pl_value(p, call->args[0]), *module = pl_value(p, call->args[1]);
    if (module->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "module", module);
    if (!pl_check_callable(p, goal))
        return false;
    Goal *g = call->goal;
    Goal *entry = pl_syntax_goal(p, goal, g->next, p->run.depth);
    entry->explicit_context = true;
    entry->compiled.context = pl_module_name(p, module);
    p->run.asked = pl_goal(p, SUCCEED, entry, g->handler, g->cut);
    return true;
}
static bool goal_at(Pl *p, Goal *g, Term *t) {
    (void)g;
    Term *module = arg(t, 1);
    if (pl_tag(module) == VARIABLE)
        return pl_instantiation(p);
    if (!is_atom(module))
        return pl_type(p, "module", module);
    Name context = module_of(module);
    Term *call = pl_map_goals(p, arg(t, 0), placed, &context, false);
    return call && unify(p, arg(t, 2), call);
}
/* Only the interest bit belongs to a clause. The library owns locations
 * and conditions, including several distinct sites in a single clause. */
static bool observe_clause(Pl *p, const PlCall *call) {
    Atom *ref = pl_value(p, call->args[0]);
    if (!pl_is_reference(ref))
        return pl_atom_type(p, "db_reference", ref);
    Clause *c = pl_referenced(p, ref);
    bool on;
    if (!c || !pl_switch(p, pl_value(p, call->args[1]), &on))
        return false;
    c->observed = on;
    return true;
}
/* nth_clause(?Head, ?N, ?Reference) counts the clauses that a predicate has
 * now. A reference says which one of which predicate it is. */
static bool nth_clause(Pl *p, const PlCall *call) {
    Atom *n = pl_value(p, call->args[1]), *ref = pl_value(p, call->args[2]);
    PlQualified q = pl_qualified(call->args[0]);
    Name module = call->module;
    bool named = false;
    Atom *head = NULL;
    for (Atom *m; (m = pl_next_module(p, &q)) && !head;)
        if (m->kind == ATOM_SYMBOL) {
            module = pl_module_name(p, m);
            named = true;
        } else
            head = q.pair;
    if (!head)
        head = q.value;
    Clause *given = NULL;
    if (ref->kind != ATOM_VAR) {
        if (!pl_is_reference(ref))
            return pl_atom_type(p, "db_reference", ref);
        if (!(given = pl_referenced(p, ref)))
            return false;
    }
    unsigned arity = 0;
    bool open = head->kind == ATOM_VAR || pl_has(head, ":", 2);
    Name name = pl_called(p, head, &arity);
    if (!open && !name)
        return pl_atom_type(p, "callable", head);
    if (open && !given)
        return head->kind == ATOM_VAR && pl_instantiation(p);
    Pred *pred = given ? given->owner
                       : pl_effective_pred(pl_lookup_procedure(p, module, name, arity));
    if (!pred || (!open && (pred->name != name || pred->arity != arity)) ||
        (given && named && !pl_inherits(p, module, pred->module)))
        return false;
    if (n->kind != ATOM_VAR && !pl_is_int64(n)) /* no predicate has more clauses than that */
        return !(n->kind == ATOM_GROUNDED && n->ground.gkind == GV_BIGINT) && pl_atom_type(p, "integer", n);
    if (open) {
        Atom *found = pl_general(p, pred->name, pred->arity, &(PlMade){0});
        if (head->kind != ATOM_VAR || (!named && pred->module != module))
            found = pl_term(p, ":", pl_module_atom(p, pred->module), found);
        if (!meet(p, head, found))
            return false;
    }
    PlAnswers answers = {0};
    Arena *pool = &p->run.scan->terms;
    int64_t at = 0;
    for (Link *l = pred->all.first; l; l = l->next) {
        if (l->clause != given && !pl_present(p, l->clause))
            continue;
        ++at;
        if (given ? l->clause == given : n->kind != ATOM_VAR && n->ground.ival == at)
            return meet(p, n, pl_integer_atom(p, at)) &&
                   (given || meet(p, ref, pl_reference_atom(p, pool, l->clause)));
        if (!given && n->kind == ATOM_VAR)
            pl_answer(p, call, &answers, NULL, pl_integer_atom(p, at),
                      pl_reference_atom(p, pool, l->clause));
    }
    return pl_answers(p, call, &answers);
}
static bool predicate_attribute(Pl *p, const PlCall *call) {
    Name module = NULL;
    Atom *head = pl_unqualified(p, call->args[0], "module", &module);
    unsigned arity = 0;
    Name name = head ? pl_called(p, head, &arity) : NULL;
    if (!name)
        return head && pl_atom_type(p, "callable", head);
    Atom *key = pl_value(p, call->args[1]);
    if (key->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", key);
    bool value;
    if (!pl_switch(p, pl_value(p, call->args[2]), &value))
        return false;
    unsigned mark = 0;
    if (pl_has(key, "trace", 0)) {
        mark = PL_HIDDEN;
        value = !value;
    } else if (pl_has(key, "public", 0))
        mark = PL_PUBLIC;
    else if (pl_has(key, "transparent", 0))
        mark = PL_TRANSPARENT;
    else if (pl_has(key, "volatile", 0))
        mark = PL_VOLATILE;
    else if (pl_has(key, "noprofile", 0))
        mark = PL_NOPROFILE;
    else if (pl_has(key, "det", 0))
        mark = PL_DET;
    else if (pl_has(key, "system", 0))
        mark = PL_LOCKED;
    else
        return pl_atom_domain(p, "predicate_property", key);
    Pred *pred = pl_lookup_procedure(p, module, name, arity);
    if (!pred || !pred->defined) {
        if (pl_reserved(p, name, arity))
            module = p->system;
        pred = pl_pred_in(p, module, name, arity, true);
    }
    if (value)
        pred->marks |= mark;
    else
        pred->marks &= ~mark;
    pl_enclose(pred);
    return true;
}

/* The program can define the predicate from now on, although it is one of the
 * system's. */
static bool redefine(Pl *p, const PlCall *call) {
    Name module = NULL;
    Atom *head = pl_unqualified(p, call->args[0], "atom", &module);
    if (!head)
        return false;
    unsigned arity;
    Name name = pl_called(p, head, &arity);
    if (!name)
        return pl_atom_type(p, "callable", head);
    Pred *pred = pl_pred_in(p, module, name, arity, true);
    if (pred->imported && !pl_reserved(p, name, arity) && !pl_library_builtin(p, name, arity))
        return true;
    if (pred->imported)
        pl_drop_import(p, pred);
    pred->system_link = false;
    pred->protected = false;
    p->redefines = pred->apart = true;
    return true;
}
bool pl_redefined(Pl *p, Name name, unsigned arity) {
    const Pred *pred = pl_pred_in(p, NULL, name, arity, false);
    return pred && !pred->protected;
}
/* '$count_message'(+Kind): statistics/2 knows how many errors and warnings
 * were printed. */
static bool count_message(Pl *p, const PlCall *call) {
    const Atom *kind = pl_scan_resolve(p, call->args[0]);
    p->statistics.errors += pl_has(kind, "error", 0);
    p->statistics.warnings += pl_has(kind, "warning", 0);
    return true;
}
/* What was freed goes back to the system. */
static bool trim_heap(Pl *p, const PlCall *call) {
    (void)p, (void)call;
#ifdef __GLIBC__
    malloc_trim(0);
#endif
    return true;
}
static bool collect(Pl *p, const PlCall *call) {
    if ((p->runtime_topics & PL_CHECK_CONTROL) && !pl_check_control(p))
        return false;
    if (call->signature->variant == HELD_NAMES)
        p->names.wanted = true;
    bool ok = call->signature->variant == NAMES ? pl_ask_sweep(p) : pl_ask_collection(p);
    return call->signature->variant == SYSTEM_MEMORY ? trim_heap(p, call) : ok;
}
static bool collect_clauses(Pl *p, const PlCall *call) {
    (void)call;
    pl_collect_clauses(p, p->borrowed_epoch);
    return true;
}
static Atom *meta_declaration(Pl *p, Name name, Name uses) {
    unsigned arity = (unsigned)strlen(uses);
    if (!arity)
        return pl_symbol_atom(p, name);
    Atom **args = pl_raw(&p->scratch, arity * sizeof(*args));
    for (unsigned i = 0; i < arity; i++)
        args[i] = use(p, uses[i]);
    return pl_term_of(p, name, args, arity);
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
    if (!pl_defined_in(p, pred))
        pred = NULL;
    /* A user definition of a built-in's name replaces the built-in. */
    return (Subject){module, name, arity, pred, !pred && pl_reserved(p, name, arity)};
}
/* The properties, as far as an unbound second argument enumerates them, and
 * the ones that have to be asked for. */
enum {
    INTERPRETED, VISIBLE, BUILT_IN, EXPORTED, FOREIGN, STATIC_PREDICATE, DYNAMIC_PREDICATE,
    VOLATILE, THREAD_LOCAL, IMPORTED_FROM, MULTIFILE_PREDICATE, DISCONTIGUOUS_PREDICATE,
    TRANSPARENT, META_PREDICATE, ARGUMENT_MODES, PUBLIC, NOPROFILE, NOTRACE, DETERMINISTIC,
    SOURCE_FILE, SOURCE_LINE, INDEXED, PRIMARY_INDEX, CLAUSE_COUNT, RULE_COUNT, GENERATION, ISO_BUILTIN, DEFINED, TABLED,
    TABLED_HOW, TABLED_SHARED, TABLED_INCREMENTAL, TABLED_MONOTONIC,
    TABLED_SUBGOAL, TABLED_ANSWER, TABLED_COUNT, INCREMENTAL, MONOTONIC,
    OPAQUE, LAZY, ABSTRACT, NON_TERMINAL, QUOTATION_SYNTAX, SINGLE_SIDED, SIZE, WRAPPED, ENUMERATED,
    AUTOLOADED = ENUMERATED, UNDEFINED, IMPLEMENTATION, PROPERTIES
};
static const PlSignature property_names[PROPERTIES] = {
    [INTERPRETED] = {"interpreted", 0}, [VISIBLE] = {"visible", 0}, [BUILT_IN] = {"built_in", 0},
    [EXPORTED] = {"exported", 0}, [FOREIGN] = {"foreign", 0}, [STATIC_PREDICATE] = {"static", 0},
    [DYNAMIC_PREDICATE] = {"dynamic", 0}, [VOLATILE] = {"volatile", 0},
    [THREAD_LOCAL] = {"thread_local", 0}, [IMPORTED_FROM] = {"imported_from", 1},
    [MULTIFILE_PREDICATE] = {"multifile", 0}, [DISCONTIGUOUS_PREDICATE] = {"discontiguous", 0},
    [TRANSPARENT] = {"transparent", 0}, [META_PREDICATE] = {"meta_predicate", 1},
    [ARGUMENT_MODES] = {"mode", 1},
    [PUBLIC] = {"public", 0}, [NOPROFILE] = {"noprofile", 0},
    [NOTRACE] = {"notrace", 0}, [DETERMINISTIC] = {"det", 0},
    [SOURCE_FILE] = {"file", 1}, [SOURCE_LINE] = {"line_count", 1},
    [INDEXED] = {"indexed", 1},
    [PRIMARY_INDEX] = {"primary_index", 1},
    [CLAUSE_COUNT] = {"number_of_clauses", 1}, [RULE_COUNT] = {"number_of_rules", 1},
    [GENERATION] = {"last_modified_generation", 1}, [ISO_BUILTIN] = {"iso", 0},
    [DEFINED] = {"defined", 0}, [TABLED] = {"tabled", 0}, [TABLED_HOW] = {"tabled", 1},
    [TABLED_SHARED] = {"tabled", 1}, [TABLED_INCREMENTAL] = {"tabled", 1},
    [TABLED_SUBGOAL] = {"tabled", 1}, [TABLED_ANSWER] = {"tabled", 1}, [TABLED_COUNT] = {"tabled", 1},
    [TABLED_MONOTONIC] = {"tabled", 1}, [INCREMENTAL] = {"incremental", 0},
    [MONOTONIC] = {"monotonic", 0}, [OPAQUE] = {"opaque", 0}, [LAZY] = {"lazy", 0},
    [ABSTRACT] = {"abstract", 1}, [NON_TERMINAL] = {"non_terminal", 0}, [SINGLE_SIDED] = {"ssu", 0}, [SIZE] = {"size", 1},
    [QUOTATION_SYNTAX] = {"quasi_quotation_syntax", 0},
    [AUTOLOADED] = {"autoload", 1}, [WRAPPED] = {"wrapped", 1},
    [UNDEFINED] = {"undefined", 0}, [IMPLEMENTATION] = {"implementation_module", 1}};
/* Describe materialised auxiliary indexes. Estimate the number of
 * candidates by asking for the key of a uniformly chosen rigid row.
 * A wildcard must be visited for every such key. A hash collision
 * between unequal keys only costs a bucket probe. */
static Atom *hash_property(Pl *p, const Postings *index, Atom *arguments, Atom *position) {
    size_t collisions = 0, links = 0, wild = 0, rigid = 0;
    double squared = 0.0;
    for (size_t j = 0; j < index->capacity; j++) {
        for (const Bucket *b = index->slots[j]; b; b = b->next) {
            collisions += b->next != NULL;
            size_t n = b->rows.count;
            links += n;
            /* Shape postings share the table. They cost space, but
             * each occurrence contributes only once to the estimate. */
            if (b->key & PL_DEEP_KEY)
                continue;
            if (!(uint32_t)b->key)
                wild += n;
            else {
                rigid += n;
                squared += (double)n * (double)n;
            }
        }
    }
    double speedup = rigid ? (double)(rigid + wild) / (squared / rigid + wild) : 1.0;
    size_t bytes = sizeof(*index) + index->capacity * sizeof(Bucket *) +
                   index->used * sizeof(Bucket) + links * sizeof(Link);
    /* A dictionary contains its tag followed by value-key pairs in key order. */
    return pl_term(p, PL_DICT, pl_symbol_atom(p, "hash"),
        arguments, pl_symbol_atom(p, "arguments"),
        pl_integer_atom(p, index->capacity), pl_symbol_atom(p, "buckets"),
        pl_integer_atom(p, collisions), pl_symbol_atom(p, "collisions"),
        pl_symbol_atom(p, "false"), pl_symbol_atom(p, "list"),
        position, pl_symbol_atom(p, "position"),
        pl_symbol_atom(p, "true"), pl_symbol_atom(p, "realised"),
        pl_integer_atom(p, bytes), pl_symbol_atom(p, "size"),
        pl_float_atom(p, speedup), pl_symbol_atom(p, "speedup"));
}

/* The primary key describes the first distinguishing argument of
 * the visible static clauses. A live dynamic table starts at one. */
static unsigned primary_index(Pl *p, const Pred *pred) {
    if (!pred->arity || pred->dynamic)
        return pred->arity != 0;
    if (pred->all.count < 2)
        return 0;
    bool nested = false;
    for (unsigned j = 0; j < pred->arity; ++j) {
        if (pred->modes && pred->modes[j] == '-')
            continue;
        uint32_t first = 0;
        bool seen = false;
        for (const Link *l = pred->all.first; l; l = l->next) {
            const Clause *c = l->clause;
            if (!pl_present(p, c))
                continue;
            uint32_t key = !j && c->body_key ? pl_first_key(c) : pl_edit_key(c, j + 1);
            if (seen && first != key)
                return j + 1;
            nested |= seen && (c->parts & pl_column(j));
            first = key;
            seen = true;
        }
    }
    return nested ? 1 : 0;
}

static Atom *indexes(Pl *p, const Pred *pred) {
    if (!pred || (!pred->columns && !pred->joint && !pred->projection))
        return NULL;
    pl_open_rows(p, (Pred *)pred);
    Atom **list = pl_raw(&p->scratch, (pred->arity + 2u) * sizeof(*list));
    Atom *empty = pl_atom_list(p, NULL, 0, NULL);
    size_t n = 0;
    for (unsigned j = 0; pred->columns && j < pred->arity; j++) {
        const PlColumn *col = &pred->columns[j];
        if (cetta_projection_retained(col->observed, pred->all.count)) {
            Atom *arg = pl_integer_atom(p, j + 1);
            list[n++] = hash_property(p, &col->index, pl_atom_list(p, &arg, 1, NULL), empty);
        }
    }
    if (pred->joint) {
        Atom *args[32];
        size_t used = 0;
        for (unsigned j = 0; j < 32; ++j)
            if (pred->rent.columns & pl_column(j))
                args[used++] = pl_integer_atom(p, j + 1);
        list[n++] = hash_property(p, pred->joint, pl_atom_list(p, args, used, NULL), empty);
    }
    if (pred->projection) {
        const CettaExprIndex *ports;
        size_t depth;
        const Postings *index = pl_part_index(pred, &ports, &depth);
        Atom **path = pl_raw(&p->scratch, depth * sizeof(*path));
        for (size_t j = 0; j < depth; j++)
            path[j] = pl_integer_atom(p, ports[j] + 1);
        list[n++] = hash_property(p, index, pl_atom_list(p, path + depth - 1, 1, NULL),
                                 pl_atom_list(p, path, depth - 1, NULL));
    }
    return n ? pl_atom_list(p, list, n, NULL) : NULL;
}

/* The clauses that a call sees, or only the rules among them. */
static int64_t count_clauses(Pl *p, const Pred *pred, bool rules) {
    Cursor cur = pl_open_rows(p, (Pred *)pred);
    int64_t n = 0;
    for (const Clause *c; (c = pl_take(p, &cur));)
        n += !rules || c->code != &p->fact;
    return n;
}
/* The property number I as a term, or NULL if S does not have it. */
static Atom *property(Pl *p, const Subject *s, unsigned i) {
    const Pred *pred = s->pred;
    bool defined = pred || s->builtin;
    /* Some of the built-ins are written in Prolog. */
    bool ours = s->builtin || (pred && (pred->system_definition ||
                                       (pred->module && pl_system_module(p, pred->module))));
    Name uses = defined ? pl_argument_uses(p, pred, s->name, s->arity) : NULL;
    Name home = pred && !(ours && pl_library_builtin(p, s->name, s->arity))
                    ? pred->module ? pred->module : "user" : "system";
    /* An import of what its module does not define. */
    Pred *entry = defined ? NULL : pl_own_pred(p, s->module, s->name, s->arity);
    const Pred *link = entry && entry->imported ? pl_effective_pred(entry) : NULL;
    Atom *value = NULL;
    bool holds = false;
    switch (i) {
    case INTERPRETED: holds = pred != NULL; break;
    case VISIBLE:
        holds = defined || (!link && pl_autoload_file(p, s->module, s->name, s->arity));
        break;
    case BUILT_IN:
        holds = ours || (pred ? pred->marks & PL_LOCKED : pl_library_builtin(p, s->name, s->arity));
        break;
    case EXPORTED: {
        const Pred *own = defined ? pl_own_pred(p, s->module, s->name, s->arity) : NULL;
        holds = own && own->exported;
        break;
    }
    case VOLATILE: holds = pred && pred->marks & PL_VOLATILE; break;
    case THREAD_LOCAL: holds = pred && pred->marks & PL_THREAD_LOCAL; break;
    case PUBLIC: holds = pred && pred->marks & PL_PUBLIC; break;
    case NOPROFILE: holds = pred && pred->marks & PL_NOPROFILE; break;
    case NOTRACE: {
        const Pred *marked = s->builtin ? pl_own_pred(p, p->system, s->name, s->arity) : pred;
        holds = marked && (marked->marks & PL_HIDDEN);
        break;
    }
    case DETERMINISTIC: holds = pred && pred->marks & PL_DET; break;
    case FOREIGN: holds = s->builtin; break;
    case STATIC_PREDICATE: holds = defined && !(pred && pred->dynamic); break;
    case DYNAMIC_PREDICATE: holds = pred && pred->dynamic; break;
    case IMPORTED_FROM:
        if (link)
            home = link->module ? link->module : "user";
        if ((defined || link) && strcmp(home, s->module ? s->module : "user"))
            value = pl_symbol_atom(p, home);
        break;
    case MULTIFILE_PREDICATE: holds = pred && pred->multifile; break;
    case DISCONTIGUOUS_PREDICATE: holds = pred && pred->discontiguous; break;
    case TRANSPARENT:
        holds = (uses && strpbrk(uses, "0123456789:^/")) || (pred && pred->marks & PL_TRANSPARENT) ||
                (s->builtin && ((s->arity == 1 && (!strcmp(s->name, "mode") ||
                                                     !strcmp(s->name, "sig_pending"))) ||
                                (s->arity == 2 && !strcmp(s->name, "sig_remove"))));
        break;
    case ARGUMENT_MODES:
        if (pred && pred->modes)
            value = meta_declaration(p, s->name, pred->modes);
        break;
    case META_PREDICATE:
        if (uses && *uses)
            value = meta_declaration(p, s->name, uses);
        break;
    case SOURCE_FILE:
    case SOURCE_LINE:
        for (const Link *l = pred ? pred->all.first : NULL; l && !value; l = l->next)
            if (l->clause->source && l->clause->died == UINT64_MAX)
                value = i == SOURCE_FILE ? pl_symbol_atom(p, l->clause->source->file)
                                         : pl_integer_atom(p, l->clause->source->line);
        break;
    case INDEXED: value = indexes(p, pred); break;
    case PRIMARY_INDEX: {
        unsigned column = pred ? primary_index(p, pred) :
                          s->builtin && s->arity && pl_signature(p, s->name, s->arity) ? 1 : 0;
        if (column)
            value = pl_integer_atom(p, column);
        break;
    }
    case CLAUSE_COUNT:
    case RULE_COUNT:
        if (pred && (pred->dynamic || (pred->all.count &&
                                     (!p->reload || count_clauses(p, pred, false)))))
            value = pl_integer_atom(p, count_clauses(p, pred, i == RULE_COUNT));
        break;
    case GENERATION:
        if (pred && (pred->dynamic || pred->all.count))
            value = pl_integer_atom(p, (int64_t)pred->revision);
        break;
    case ISO_BUILTIN: holds = s->builtin && pl_fixed_name(p, s->name, s->arity); break;
    case DEFINED: holds = defined; break;
    case TABLED: holds = pred && pred->tabled; break;
    case TABLED_HOW:
        if (pred && pred->tabled)
            value = pl_symbol_atom(p, pred->kept & PL_SUBSUMPTIVE ? "subsumptive" : "variant");
        break;
    case TABLED_SUBGOAL:
    case TABLED_ANSWER:
    case TABLED_COUNT:
        if (pred && pred->tabled && pred->limits) {
            uint64_t bound = i == TABLED_SUBGOAL ? pred->limits->subgoal
                             : i == TABLED_ANSWER ? pred->limits->answer : pred->limits->count;
            Name label = i == TABLED_SUBGOAL ? "subgoal_abstract"
                         : i == TABLED_ANSWER ? "answer_abstract" : "max_answers";
            if (bound)
                value = pl_term(p, label, pl_integer_atom(p, (int64_t)(bound - 1)));
        }
        break;
    case TABLED_SHARED:
        if (pred && pred->tabled && pred->kept & PL_SHARED)
            value = pl_symbol_atom(p, "shared");
        break;
    case TABLED_INCREMENTAL:
        if (pred && pred->tabled && pred->kept & PL_INCREMENTAL)
            value = pl_symbol_atom(p, "incremental");
        break;
    case TABLED_MONOTONIC:
        if (pred && pred->tabled && pred->kept & PL_MONOTONIC)
            value = pl_symbol_atom(p, "monotonic");
        break;
    case INCREMENTAL: holds = pred && pred->kept & PL_INCREMENTAL; break;
    case MONOTONIC: holds = pred && pred->kept & PL_MONOTONIC; break;
    case OPAQUE: holds = pred && pred->kept & PL_UNFOLLOWED; break;
    case LAZY: holds = pred && pred->kept & PL_LAZY; break;
    case ABSTRACT:
        if (pred && pred->kept & PL_ABSTRACT)
            value = pl_integer_atom(p, 0);
        break;
    case NON_TERMINAL: holds = pred && pred->nonterminal; break;
    case QUOTATION_SYNTAX: holds = pred && pred->quasi_syntax; break;
    case SINGLE_SIDED: holds = pred && pred->matches; break;
    case SIZE:
        if (pred) {
            size_t bytes = sizeof(*pred);
            for (const Link *l = pred->all.first; l; l = l->next)
                bytes += sizeof(*l) + sizeof(*l->clause) + l->clause->bytes;
            value = pl_integer_atom(p, (int64_t)bytes);
        }
        break;
    case AUTOLOADED: {
        entry = pl_pred_in(p, s->module, s->name, s->arity, false);
        bool own = (entry && entry->promised) || !pl_library_builtin(p, s->name, s->arity);
        Name file = own ? pl_autoload_file(p, s->module, s->name, s->arity) : NULL;
        value = file ? pl_symbol_atom(p, file) : NULL;
        break;
    }
    case WRAPPED:
        if (pred && pred->tabled) {
            Atom **names = NULL, *name;
            size_t count = 0, room = 0;
            if (pred->wrapping) {
                PlListWalk walk = pl_walk_list(pred->wrapping->names);
                while (pl_next_item(p, &walk, &name) == PL_ITEM)
                    PUSH_TEMP(names, count, room, name);
            }
            PUSH_TEMP(names, count, room, pl_symbol_atom(p, "table"));
            value = pl_atom_list(p, names, count, NULL);
            pl_drop(names);
        } else if (pred && pred->wrapping)
            value = pl_own_image(p, pred->wrapping->names);
        break;
    case UNDEFINED:
        entry = defined ? NULL : pl_pred_in(p, s->module, s->name, s->arity, false);
        holds = entry && (entry->promised || !pl_autoload_file(p, s->module, s->name, s->arity));
        break;
    case IMPLEMENTATION:
        if (!defined && !pl_library_builtin(p, s->name, s->arity) &&
            !(home = pl_autoload_module(p, s->module, s->name, s->arity)))
            home = s->module ? s->module : "user";
        value = pl_symbol_atom(p, home);
        break;
    }
    if (property_names[i].arity)
        return value ? pl_term(p, property_names[i].name, value) : NULL;
    return holds ? pl_symbol_atom(p, property_names[i].name) : NULL;
}
/* What predicate_property/2 asks for: the property number ONE, or with
 * PROPERTIES all that are enumerated. SUBJECT is what the answers bind: the
 * unbound module before a head, an unbound head, or the pair of both. */
typedef struct {
    Pl *session;
    PlCall call;
    Atom *subject, *module, *head;
    unsigned one;
    PlAnswers answers;
    PlMade made;
} Asked;
static void add_properties(Pl *p, Asked *a, const Subject *s) {
    Atom *subject = NULL;
    unsigned end = a->one == TABLED_HOW   ? TABLED_COUNT + 1
                   : a->one < PROPERTIES ? a->one + 1 : ENUMERATED;
    for (unsigned i = a->one < PROPERTIES ? a->one : 0; i < end; i++) {
        Atom *found = property(p, s, i);
        if (!found)
            continue;
        if (!subject) {
            Atom *module = a->module ? pl_module_atom(p, s->module) : NULL;
            Atom *head = a->head ? pl_general(p, s->name, s->arity, &a->made) : NULL;
            subject = module && head ? pl_term(p, ":", module, head)
                      : module       ? module
                      : head         ? head
                                     : a->subject;
        }
        pl_answer(p, &a->call, &a->answers, subject, found, NULL);
    }
}
/* A built-in that a library defines is one before it is loaded. */
static void add_library_builtin(void *asked, Name name, unsigned arity) {
    Asked *a = asked;
    Pl *p = a->session;
    Pred *own = pl_own_pred(p, p->system, name, arity);
    if (!own || !pl_effective_pred(own)->defined)
        add_properties(p, a, &(Subject){p->system, name, arity, NULL, true});
}
/* Whether the library has to be loaded that defines the predicate. */
static bool needs_definition(Pl *p, unsigned property, Name module, Name name, unsigned arity) {
    switch (property) {
    case VISIBLE:
    case BUILT_IN:
    case ISO_BUILTIN:
    case UNDEFINED:
    case AUTOLOADED: return false;
    case IMPLEMENTATION:
        return !pl_auto_clauses(p, module, name, arity) &&
               pl_autoload_file(p, module, name, arity) &&
               !pl_autoload_module(p, module, name, arity);
    default: return true;
    }
}
/* predicate_property/2. An unbound head or module stands for the predicates
 * that the modules define or import. */
static bool predicate_property(Pl *p, const PlCall *call) {
    PlQualified q = pl_qualified(call->args[0]);
    Atom *module = NULL, *prop = pl_value(p, call->args[1]);
    for (Atom *m; (m = pl_next_module(p, &q)); module = m)
        if (m->kind != ATOM_VAR && m->kind != ATOM_SYMBOL)
            return false;
    unsigned arity = 0, i = PROPERTIES;
    Atom *head = q.value;
    Name name = pl_called(p, head, &arity);
    if (prop->kind != ATOM_VAR)
        for (i = 0; i < PROPERTIES && !pl_has(prop, property_names[i].name, property_names[i].arity);)
            i++;
    bool any = head->kind == ATOM_VAR, anywhere = module && module->kind == ATOM_VAR;
    if ((!any && (!name || pl_has(head, ":", 2))) || (i == PROPERTIES && prop->kind != ATOM_VAR))
        return false;
    Name from = module && !anywhere ? pl_module_name(p, module) : NULL;
    Asked a = {.session = p, .call = *call, .one = i, .module = anywhere ? module : NULL,
               .head = any ? head : NULL};
    a.subject = any && anywhere ? q.pair : anywhere ? module : head;
    Atom *targets[] = {a.subject, prop};
    a.call.args = targets;
    if (!any && !anywhere) {
        if (pl_autoloads(p) && !pl_reserved(p, name, arity)) {
            const Pred *seen = pl_lookup_procedure(p, from, name, arity);
            if (!seen || !seen->defined) {
                bool loads = needs_definition(p, i, from, name, arity);
                if (loads && pl_load_first(p, call, from, name, arity))
                    return false;
                if ((loads || !pl_autoload_file(p, from, name, arity)) && pl_looks_for_indexes(p))
                    return pl_run_first(p, call, "reload_library_index");
            }
        }
        Subject s = subject(p, from, name, arity);
        if (i < PROPERTIES && i != TABLED_HOW) {
            Atom *found = property(p, &s, i);
            return found && meet(p, prop, found);
        }
        add_properties(p, &a, &s);
        return pl_answers(p, &a.call, &a.answers);
    }
    for (Pred *entry = p->predicates.first; entry; entry = entry->later) {
        if ((!anywhere && entry->module != from) ||
            (!any && (entry->name != name || entry->arity != arity)))
            continue;
        Subject s = {entry->module, entry->name, entry->arity, pl_effective_pred(entry), false};
        if (i == UNDEFINED)
            s = subject(p, entry->module, entry->name, entry->arity);
        else if (!pl_defined_in(p, s.pred))
            continue;
        add_properties(p, &a, &s);
    }
    if (anywhere || (from && !strcmp(from, "system"))) {
        Subject s = {p->system, name, arity, NULL, true};
        if (any) {
            for (uint32_t at = 0; pl_next_builtin(p, &at, &s.name, &s.arity);)
                add_properties(p, &a, &s);
            pl_each_library_predicate(p, false, add_library_builtin, &a);
        } else if (pl_reserved(p, name, arity))
            add_properties(p, &a, &s);
        else if (pl_library_builtin(p, name, arity))
            add_library_builtin(&a, name, arity);
    }
    return pl_answers(p, &a.call, &a.answers);
}

bool pl_swi_builtin(Pl *p, Goal *g, bool *found) {
    Term *t = deref(g->term);
    Term *x = pl_arity(t) ? arg(t, 0) : NULL, *y = pl_arity(t) > 1 ? arg(t, 1) : NULL;
    *found = true;
    PlOperation run = pl_operation(p, pl_name(t), pl_arity(t));
    if (run)
        return run(p, g, t);
    if (has(t, "$expand_phrase", 2))
        return pl_expand_phrase(p, x, y);
    if (has(t, "$load_goal", 2))
        return pl_load_next(p, x, y);
    if (has(t, "$load_outcome", 2))
        return pl_load_outcome(p, x, y);
    if (has(t, "$load_terms", 3))
        return pl_load_terms(p, x, y, arg(t, 2));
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
    if (has(t, "$dcg_clause", 2)) {
        Term *clause = pl_expand_dcg(p, x);
        return clause && unify(p, y, clause);
    }
    *found = false;
    return false;
}
