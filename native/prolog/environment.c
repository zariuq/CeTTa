#define _DEFAULT_SOURCE /* tm_gmtoff */
#include <float.h>
#include <limits.h>
#include <time.h>
#include <unistd.h>
#include "streams.h"
#include "src/library.h"
#include "native/unicode_class_v1.h"
#include "swi_term_hash.h"

/* Flags whose value directs the engine. A flag without a list of values
 * cannot be changed. SWI has the flags after double_quotes as well. */
enum {
    BOUNDED,
    MAX_INTEGER,
    MIN_INTEGER,
    ROUNDING_FUNCTION,
    MAX_ARITY,
    CHAR_CONVERSION,
    DEBUG,
    UNKNOWN,
    DOUBLE_QUOTES,
    BACK_QUOTES,
    ENCODING,
    DIALECT,
    OPTIMISE,
    DEBUG_INFO,
    XREF,
    AUTOLOAD,
    ISO,
    PREFER_RATIONALS,
    OVERFLOW,
    ZERO_DIV,
    UNDEFINED,
    UNDERFLOW_,
    ROUNDING,
    RATIONAL_SYNTAX,
    ESCAPES,
    UNICODE_ESCAPES,
    VAR_PREFIX,
    TYPE_CHECK,
    OCCURS_CHECK,
    MAX_INTEGER_SIZE,
    UNICODE_ATOMS,
    UNICODE_SYNTAX,
    NORMALIZE_HOOK,
    ENGINE_FLAGS
};
static const char truth_values[] = "true on false off";
static const struct {
    Name name;
    const char *values;
} engine_flags[ENGINE_FLAGS] = {
    [BOUNDED] = {"bounded", ""},
    [MAX_INTEGER] = {"max_integer", ""},
    [MIN_INTEGER] = {"min_integer", ""},
    [ROUNDING_FUNCTION] = {"integer_rounding_function", ""},
    [MAX_ARITY] = {"max_arity", ""},
    [CHAR_CONVERSION] = {"char_conversion", truth_values},
    [DEBUG] = {"debug", truth_values},
    [UNKNOWN] = {"unknown", "error warning fail"},
    [DOUBLE_QUOTES] = {"double_quotes", "atom codes chars string"},
    [BACK_QUOTES] = {"back_quotes", "codes chars string symbol_char"},
    [ENCODING] = {"encoding", "utf8"},
    [DIALECT] = {"dialect", ""},
    [OPTIMISE] = {"optimise", truth_values},
    [DEBUG_INFO] = {"generate_debug_info", truth_values},
    [XREF] = {"xref", truth_values},
    [AUTOLOAD] = {"autoload", "true false explicit user user_or_explicit"},
    [ISO] = {"iso", truth_values},
    [PREFER_RATIONALS] = {"prefer_rationals", truth_values},
    [OVERFLOW] = {"float_overflow", "error infinity"},
    [ZERO_DIV] = {"float_zero_div", "error infinity"},
    [UNDEFINED] = {"float_undefined", "error nan"},
    [UNDERFLOW_] = {"float_underflow", "ignore error"},
    [ROUNDING] = {"float_rounding", "to_nearest to_positive to_negative to_zero"},
    [RATIONAL_SYNTAX] = {"rational_syntax", "compatibility natural"},
    [ESCAPES] = {"character_escapes", truth_values},
    [UNICODE_ESCAPES] = {"character_escapes_unicode", truth_values},
    [VAR_PREFIX] = {"var_prefix", truth_values},
    [TYPE_CHECK] = {"stream_type_check", "loose true false"},
    [OCCURS_CHECK] = {"occurs_check", "false true error"},
    [MAX_INTEGER_SIZE] = {"max_integer_size", "integer"},
    [UNICODE_ATOMS] = {"unicode_atoms", "accept reject error nfc"},
    [UNICODE_SYNTAX] = {"unicode_syntax_version", ""},
    [NORMALIZE_HOOK] = {"atom_normalize_hook", truth_values},
};
static const Name autoload_values[] = {
    [0] = "false",
    [PL_DECLARED_FILES] = "explicit",
    [PL_USER_LIBRARIES] = "user",
    [PL_USER_LIBRARIES | PL_DECLARED_FILES] = "user_or_explicit",
    [PL_LIBRARIES | PL_USER_LIBRARIES | PL_DECLARED_FILES] = "true",
};
static const Name cycle_values[] = {
    [CETTA_CYCLE_CLOSE] = "false", [CETTA_CYCLE_FAIL] = "true", [CETTA_CYCLE_REPORT] = "error"};
/* The other flags of the SWI profile are a program's own. A flag has the
 * type of its first value unless it is declared with another. */
typedef enum { ANY, BOOLEAN, ATOM, INTEGRAL, FLOATING } FlagType;
struct PlFlag {
    struct PlFlag *next;
    Name name;
    FlagType type;
    bool fixed;
    bool truth;    /* asked about, it understands on, off, 0 and 1 as well */
    Atom *choices; /* the values of the type oneof(List) */
    Atom *value;
    Arena store; /* of the value, once it has been set again */
};
/* A value is an atom, or else a number. */
static const struct {
    Name name, atom;
    bool fixed, truth;
    int64_t integer;
    double real;
} initial_flags[] = {
    {"access_level", "user"},
    {"address_bits", .fixed = true, .integer = 64},
    {"agc_margin", .integer = 10000},
#if defined(__x86_64__) && defined(__linux__)
    {"arch", "x86_64-linux", true},
#elif defined(__aarch64__) && defined(__linux__)
    {"arch", "aarch64-linux", true},
#elif defined(__aarch64__) && defined(__APPLE__)
    {"arch", "arm64-darwin", true},
#elif defined(__APPLE__)
    {"arch", "x86_64-darwin", true},
#endif
    {"colon_sets_calling_context", "true", true},
    {"debug_on_error", "true", .truth = true},
    {"debugger_show_context", "false"},
    {"determinism_error", "error"},
    {"dir_sep", "/", true},
    {"editor", "default"},
    {"emacs_inferior_process", "false"},
    {"emulated_dialect", "swi"},
    {"epilog", "false"},
    {"file_name_case_handling", "case_sensitive"},
    {"file_name_variables", "false", .truth = true},
    {"fileerrors", "true", .truth = true},
    {"float_max", .fixed = true, .real = DBL_MAX},
    {"float_min", .fixed = true, .real = DBL_MIN},
    {"float_max_integer", .fixed = true, .real = 9007199254740992.0},
    {"float_min_integer", .fixed = true, .real = -9007199254740992.0},
    {"gc", "true", .truth = true},
    {"gc_thread", "false"},
    {"large_files", "true", true},
    {"last_call_optimisation", "true", .truth = true},
    {"max_char_code", .fixed = true, .integer = 0x10ffff},
    {"max_procedure_arity", .fixed = true, .integer = PL_SWI_PROCEDURE_ARITY},
    {"max_tagged_integer", .fixed = true, .integer = CETTA_SWI_TAGGED_MAX},
    {"min_tagged_integer", .fixed = true, .integer = -CETTA_SWI_TAGGED_MAX - 1},
#if defined(__linux__)
    {"linux", "true", true},
#elif defined(__APPLE__)
    {"apple", "true", true},
#endif
    {"on_error", "print"},
    {"on_warning", "print"},
    {"optimise_unify", "true", .truth = true},
    {"packs", "true"},
    {"path_max", .fixed = true, .integer = PATH_MAX},
    {"path_sep", ":", true},
    {"pipe", "true", true},
    {"posix_shell", "/bin/sh"},
    {"prompt_alternatives_on", "determinism"},
    {"protect_static_code", "false", true, true},
    {"rationals", "true", true},
    {"report_error", "true", .truth = true},
    {"sandboxed_load", "false"},
#if defined(__APPLE__)
    {"shared_object_extension", "dylib", true},
    {"shared_object_search_path", "DYLD_LIBRARY_PATH", true},
#else
    {"shared_object_extension", "so", true},
    {"shared_object_search_path", "LD_LIBRARY_PATH", true},
#endif
    {"shared_table_space", .integer = PL_STACK_LIMIT},
    {"signals", "true", true, true},
    {"source_search_working_directory", "true"},
    {"stack_limit", .integer = PL_STACK_LIMIT},
    {"table_space", .integer = PL_STACK_LIMIT},
    {"theme", "default"},
    {"threads", "false", true},
    {"toplevel_extra_white_line", "true"},
    {"toplevel_mode", "backtracking"},
    {"toplevel_name_variables", "true"},
    {"toplevel_print_anon", "false"},
    {"toplevel_print_factorized", "false"},
    {"toplevel_prompt", "~m~d~l~! ?- "},
    {"toplevel_residue_vars", "false"},
    {"toplevel_var_size", .integer = 1000},
    {"trace_gc", "false"},
    {"traditional", "false", true},
    {"tty_control", "false", .truth = true},
    {"unix", "true", true},
    {"user_flags", "silent", true},
    {"verbose", "silent"},
    {"verbose_autoload", "false"},
    {"verbose_file_search", "false"},
    {"verbose_load", "silent"},
    {"version", .fixed = true, .integer = 100121},
    {"warn_autoload", "false"},
    {"warn_override_implicit_import", "true", .truth = true},
    {"xdg", "true", true},
};
static Atom *truth_value(Pl *p, bool value) {
    if (pl_swi(p))
        return pl_symbol_atom(p, value ? "true" : "false");
    return pl_symbol_atom(p, value ? "on" : "off");
}
static Atom *made(Atom *a) {
    if (!a)
        pl_exhausted();
    return a;
}
static FlagType type_of(const Pl *p, const Atom *v) {
    if (v->kind == ATOM_SYMBOL || cetta_term_is_nil(v, p->lists))
        return pl_truth(v) < 0 ? ATOM : BOOLEAN;
    return pl_is_int64(v) || pl_is_bigint(v) ? INTEGRAL : pl_is_float(v) ? FLOATING : ANY;
}
/* VALUE lies in the session's own storage. */
static struct PlFlag *new_flag(Pl *p, struct PlFlag *next, Name name, Atom *value) {
    struct PlFlag *f = pl_alloc(&p->db, sizeof(*f));
    *f = (struct PlFlag){.next = next, .name = name, .value = value};
    f->type = type_of(p, value);
    arena_init(&f->store);
    return f;
}
/* A flag that takes any term, and that is there from the start. */
static struct PlFlag *term_flag(Pl *p, struct PlFlag *next, const char *name, Atom *value, bool fixed) {
    struct PlFlag *f = new_flag(p, next, intern(p, name), value);
    f->type = ANY;
    f->fixed = fixed;
    return f;
}
/* A list of options NAME(VALUE), where a value that is no atom is a number. */
typedef struct {
    Name name, atom;
    int64_t integer;
} WriteOption;
static Atom *write_options(Pl *p, const WriteOption *options, size_t n) {
    Atom *dot = made(atom_symbol_id(&p->db, p->lists.cell)), *list = made(cetta_term_nil(&p->db, p->lists));
    while (n--) {
        Atom *value = options[n].atom ? pl_symbol_atom(p, options[n].atom)
                                      : made(atom_int(&p->db, options[n].integer));
        value = made(atom_expr2(&p->db, pl_symbol_atom(p, options[n].name), value));
        list = made(atom_expr3(&p->db, dot, value, list));
    }
    return list;
}
static Atom *arguments(Pl *p, int first) {
    Atom *dot = made(atom_symbol_id(&p->db, p->lists.cell)), *list = made(cetta_term_nil(&p->db, p->lists));
    for (int i = p->argc; i > first; --i)
        list = made(atom_expr3(&p->db, dot, pl_symbol_atom(p, p->argv[i - 1]), list));
    return list;
}
static void store_flag(struct PlFlag *f, Atom *value) {
    Arena store;
    arena_init(&store);
    Atom *copy = atom_deep_copy(&store, value);
    if (!copy) {
        arena_free(&store);
        pl_exhausted();
    }
    arena_free(&f->store);
    f->store = store;
    f->value = copy;
}
static struct PlFlag *program_flags(Pl *p) {
    if (p->flags_of_program)
        return p->flags_of_program;
    Arena *pool = &p->db;
    struct PlFlag *flags = NULL;
    for (size_t i = 0; i < sizeof(initial_flags) / sizeof(*initial_flags); i++) {
        Atom *value = initial_flags[i].atom        ? pl_symbol_atom(p, initial_flags[i].atom)
                      : initial_flags[i].real != 0 ? made(atom_float(pool, initial_flags[i].real))
                                                   : made(atom_int(pool, initial_flags[i].integer));
        flags = new_flag(p, flags, intern(p, initial_flags[i].name), value);
        flags->fixed = initial_flags[i].fixed;
        flags->truth = initial_flags[i].truth;
    }
    Atom *dot = made(atom_symbol_id(pool, p->lists.cell)), *none = made(cetta_term_nil(pool, p->lists));
    Atom *version[] = {pl_symbol_atom(p, "swi"), made(atom_int(pool, 10)), made(atom_int(pool, 1)),
                       made(atom_int(pool, 21)), none};
    flags = new_flag(p, flags, intern(p, "version_data"), made(atom_expr(pool, version, 5)));
    flags->fixed = true;
    flags = new_flag(p, flags, intern(p, "message_context"),
                     made(atom_expr3(pool, dot, pl_symbol_atom(p, "thread"), none)));
    static const WriteOption answers[] = {{"quoted", "true"}, {"portray", "true"},
                                          {"max_depth", .integer = 10}, {"spacing", "next_argument"}},
                             printed[] = {{"portray", "true"}, {"quoted", "true"}, {"numbervars", "true"}};
    flags = term_flag(p, flags, "answer_write_options", write_options(p, answers, 4), false);
    flags = term_flag(p, flags, "print_write_options", write_options(p, printed, 3), false);
    flags = term_flag(p, flags, "toplevel_goal", pl_symbol_atom(p, p->prompts ? "default" : "halt"), false);
    flags = term_flag(p, flags, "qcompile", pl_symbol_atom(p, "false"), false);
    flags = term_flag(p, flags, "argv", arguments(p, p->first_arg), false);
    flags = term_flag(p, flags, "os_argv", arguments(p, 0), false);
    char program[PATH_MAX];
    if (p->argc && cetta_library_resolve_exec_path(*p->argv, program)) {
        flags = new_flag(p, flags, intern(p, "executable"), pl_symbol_atom(p, program));
        flags->fixed = true;
    }
    if (p->library_root) {
        size_t n = strlen(p->library_root) - 1;
        char *home = pl_raw(&p->scratch, n + 1);
        memcpy(home, p->library_root, n);
        home[n] = '\0';
        flags = new_flag(p, flags, intern(p, "home"), pl_symbol_atom(p, home));
        flags->fixed = true;
    }
    if (p->program_file)
        flags = new_flag(p, flags, intern(p, "associated_file"), pl_symbol_atom(p, p->program_file));
    time_t now = time(NULL);
    struct tm here;
    if (localtime_r(&now, &here)) {
        int64_t west = -(int64_t)here.tm_gmtoff + (here.tm_isdst > 0 ? 3600 : 0);
        flags = new_flag(p, flags, intern(p, "timezone"), made(atom_int(pool, west)));
        flags->fixed = true;
    }
    /* A terminal shows colors, and only there the flag exists from the start. */
    const char *terminal = getenv("TERM");
    bool colors = terminal && strcmp(terminal, "dumb");
    for (int i = 0; i < PL_USUAL; i++)
        colors = colors && p->user[i] && pl_is_terminal(p->user[i]);
    if (colors)
        flags = new_flag(p, flags, intern(p, "color_term"), pl_symbol_atom(p, "true"));
    const char *directory = getenv("TMPDIR");
    flags = new_flag(p, flags, intern(p, "tmp_dir"),
                     pl_symbol_atom(p, directory && *directory ? directory : "/tmp"));
    flags = new_flag(p, flags, intern(p, "pid"), made(atom_int(pool, getpid())));
    flags->fixed = true;
    flags = new_flag(p, flags, intern(p, "cpu_count"),
                     made(atom_int(pool, sysconf(_SC_NPROCESSORS_ONLN))));
    return p->flags_of_program = flags;
}
void pl_free_flags(Pl *p) {
    for (struct PlFlag *f = p->flags_of_program; f; f = f->next)
        arena_free(&f->store);
}
static struct PlFlag *program_flag(Pl *p, Name name) {
    struct PlFlag *f = program_flags(p);
    while (f && f->name != name)
        f = f->next;
    return f;
}
/* What the program's flag NAME is, if that is an atom. */
Name pl_flag_atom(Pl *p, const char *name) {
    const struct PlFlag *f = program_flag(p, intern(p, name));
    return f && f->value->kind == ATOM_SYMBOL ? pl_symbol_spelling(p, atom_symbol_current_id(f->value)) : NULL;
}
/* The goal that follows the program in the place of a prompt, or NULL. */
Term *pl_toplevel_goal(Pl *p) {
    const struct PlFlag *f = p->flags_of_program ? program_flag(p, intern(p, "toplevel_goal")) : NULL;
    if (!f || pl_has(f->value, "default", 0) || pl_has(f->value, "prolog", 0))
        return NULL;
    if (pl_has(f->value, "halt", 0)) {
        p->prompts = false;
        return NULL;
    }
    pl_idle_scan(p);
    return pl_copy(p, &p->db, pl_fault_culprit(p, f->value), false);
}
/* The flag cpu_count, or 0 while the program has not used its flags. */
unsigned pl_workers(Pl *p) {
    const struct PlFlag *f = p->flags_of_program ? program_flag(p, intern(p, "cpu_count")) : NULL;
    int64_t n = f && pl_is_int64(f->value) ? f->value->ground.ival : 0;
    return n < 1 ? 0 : n > 1024 ? 1024 : (unsigned)n;
}
Name pl_temporary_directory(Pl *p) {
    Name directory = pl_flag_atom(p, "tmp_dir");
    return directory ? directory : "/tmp";
}
/* V as a value of this type, or NULL. Every number has a floating value. */
static Atom *converted(Pl *p, FlagType type, Atom *v) {
    switch (type) {
    case ANY: return v;
    case BOOLEAN: return pl_truth(v) < 0 ? NULL : truth_value(p, pl_truth(v));
    case ATOM: return v->kind == ATOM_SYMBOL || cetta_term_is_nil(v, p->lists) ? v : NULL;
    case INTEGRAL: return pl_is_int64(v) || pl_is_bigint(v) ? v : NULL;
    case FLOATING: return pl_is_number(v) ? pl_evaluated(p, pl_term(p, "float", v)) : NULL;
    }
    return NULL;
}
static bool among(Pl *p, Atom *choices, Atom *v) {
    PlListWalk walk = pl_walk_list(choices);
    for (Atom *choice; pl_next_item(p, &walk, &choice) == PL_ITEM;)
        if (!pl_compare_active(p, choice, v))
            return true;
    return false;
}
/* X as the flag stores it, or NULL with an error. */
static Atom *typed(Pl *p, FlagType type, Atom *choices, Atom *x) {
    static const Name names[] = {
        [BOOLEAN] = "bool", [ATOM] = "atom", [INTEGRAL] = "integer", [FLOATING] = "float"};
    Atom *v = converted(p, type, pl_ordered_image(p, x));
    if (!v) {
        if (!p->error)
            pl_atom_type(p, names[type], x);
    } else if (choices && !among(p, choices, v)) {
        pl_fault(p, binary(p, "domain_error", unary(p, "oneof", pl_fault_culprit(p, choices)),
                           pl_fault_culprit(p, v)));
        return NULL;
    }
    return v;
}
/* The engine's flag of this name, or ENGINE_FLAGS. */
static unsigned engine_flag(const Pl *p, Name name) {
    unsigned end = pl_swi(p) ? ENGINE_FLAGS : BACK_QUOTES;
    for (unsigned k = 0; k < end; k++)
        if (*name == *engine_flags[k].name && !strcmp(name, engine_flags[k].name))
            return k;
    return ENGINE_FLAGS;
}
/* The name of a flag, or NULL with an error for what is none; a variable is ANY flag.
 * In the SWI profile it can come after the MODULE that is asked. */
static Atom *flag_name(Pl *p, Atom *x, bool any, Name *module) {
    PlQualified q = pl_qualified(x);
    *module = pl_source_module(p);
    for (Atom *m; pl_swi(p) && (m = pl_next_module(p, &q)); *module = pl_module_name(p, m))
        if (m->kind != ATOM_SYMBOL) {
            pl_atom_type(p, "atom", q.pair);
            return NULL;
        }
    Atom *flag = pl_value(p, q.value);
    if (flag->kind == ATOM_SYMBOL || (any && flag->kind == ATOM_VAR))
        return flag;
    pl_atom_type(p, "atom", flag);
    return NULL;
}
static const Name flag_types[] = {
    [ANY] = "term", [BOOLEAN] = "boolean", [ATOM] = "atom",
    [INTEGRAL] = "integer", [FLOATING] = "float"};

static Atom *type_term(Pl *p, FlagType type, Atom *choices) {
    return choices ? pl_term(p, "oneof", pl_own_image(p, choices))
                   : pl_symbol_atom(p, flag_types[type]);
}
/* The type that an option names, and its choices if it is a oneof(List). */
static bool declared_type(Pl *p, Atom *x, FlagType *type, Atom **choices) {
    *choices = NULL;
    *type = ATOM;
    if (pl_has(x, "oneof", 1)) {
        PlListWalk walk = pl_walk_list(x->expr.elems[1]);
        PlListPart part;
        for (Atom *choice; (part = pl_next_item(p, &walk, &choice)) == PL_ITEM;)
            if (pl_scan_resolve(p, choice)->kind != ATOM_SYMBOL)
                return pl_atom_type(p, "atom", choice);
        if (part != PL_LIST_END)
            return pl_atom_type(p, "list", walk.rest);
        *choices = pl_ordered_image(p, x->expr.elems[1]);
        return true;
    }
    for (size_t i = 0; i < sizeof(flag_types) / sizeof(*flag_types); i++)
        if (pl_has(x, flag_types[i], 0)) {
            *type = (FlagType)i;
            return true;
        }
    return x->kind == ATOM_VAR ? pl_instantiation(p) : pl_atom_domain(p, "prolog_flag_type", x);
}
/* set_prolog_flag(+Name, +Value). The type of a flag stays the same. The hooks of
 * themes learn of another theme before the flag names it, and can refuse it. */
static bool set_flag(Pl *p, const PlCall *call, struct PlFlag *f, Atom *flag) {
    if (f->fixed)
        return pl_atom_permission(p, "modify", "flag", flag);
    Atom *value = typed(p, f->type, f->choices, call->args[1]);
    if (!value)
        return false;
    if (!call->goal->asked && !strcmp(f->name, "theme") && pl_compare_active(p, f->value, value))
        return pl_run_before(p, call, pl_term(p, "$theme", value));
    if (!strcmp(f->name, "stack_limit")) {
        if (pl_compare_active(p, value, pl_integer_atom(p, 0)) < 0)
            return pl_atom_domain(p, "not_less_than_zero", value);
        if (!pl_is_int64(value))
            return pl_fault(p, unary(p, "representation_error",
                                     unary(p, "int64_t", pl_fault_culprit(p, value))));
        enum { LEAST = 1 << 14 };
        if (value->ground.ival < LEAST)
            return pl_atom_permission(p, "limit", "stacks", value);
        /* A collection tells whether the query keeps to it. */
        p->stack_limit = (size_t)value->ground.ival;
        if (p->run.scan)
            pl_ask_collection(p);
    }
    store_flag(f, value);
    return true;
}
static bool set_engine_flag(Pl *p, unsigned k, Name module, Atom *flag, Atom *x);
/* create_prolog_flag(+Name, +Value, +Options). A flag that exists is set, and
 * of the options only keep(true) counts: its value stays, unless it does not have
 * the type that is declared now. */
bool pl_create_flag(Pl *p, const PlCall *call) {
    Name module;
    Atom *flag = flag_name(p, call->args[0], false, &module), *x = call->args[1];
    if (!flag)
        return false;
    bool fixed = false, keep = false, declared = false;
    FlagType type = ANY;
    Atom *choices = NULL, *option;
    PlListWalk walk = pl_walk_list(call->args[2]);
    Name name;
    for (Atom *v; (v = pl_next_option(p, &walk, &option, &name));) {
        if (!strcmp(name, "access")) {
            fixed = pl_has(v, "read_only", 0);
            if (v->kind != ATOM_SYMBOL)
                return pl_atom_type(p, "atom", v);
            if (!fixed && !pl_has(v, "read_write", 0))
                return pl_atom_domain(p, "prolog_flag_access", v);
        } else if (!strcmp(name, "keep")) {
            if (!pl_switch(p, v, &keep))
                return false;
        } else if (!strcmp(name, "type")) {
            if (!declared_type(p, v, &type, &choices))
                return false;
            declared = true;
        }
    }
    if (p->error)
        return false;
    name = pl_symbol_spelling(p, atom_symbol_current_id(flag));
    unsigned k = engine_flag(p, name);
    if (k < ENGINE_FLAGS)
        return set_engine_flag(p, k, module, flag, x);
    struct PlFlag *f = program_flag(p, name);
    if (f && (!keep || f->fixed))
        return set_flag(p, call, f, flag);
    if (f && !declared)
        return true;
    Atom *value = f ? converted(p, type, f->value) : NULL;
    if (!value || (choices && !among(p, choices, value))) {
        value = p->error ? NULL : typed(p, type, choices, x);
        if (value && f && !call->goal->asked) {
            Atom *warning = pl_term(p, "prolog_flag_invalid_preset", flag,
                                    pl_own_image(p, f->value), type_term(p, type, choices), value);
            return pl_run_before(p, call, pl_term(p, "print_message",
                                                  pl_symbol_atom(p, "warning"), warning));
        }
    }
    if (!value)
        return false;
    if (atom_has_vars(value))
        return pl_instantiation(p);
    if (choices)
        choices = made(atom_deep_copy(&p->db, choices));
    if (!declared)
        value = converted(p, type = type_of(p, value), value);
    if (f)
        store_flag(f, value);
    else {
        f = new_flag(p, p->flags_of_program, name, made(atom_deep_copy(&p->db, value)));
        p->flags_of_program = f;
    }
    f->type = type;
    f->choices = choices;
    f->fixed = fixed;
    return true;
}
/* '$remove_flag'(+Name): the end of a flag that a program has made. */
bool pl_remove_flag(Pl *p, const PlCall *call) {
    Name module;
    Atom *flag = flag_name(p, call->args[0], false, &module);
    if (!flag)
        return false;
    Name name = pl_symbol_spelling(p, atom_symbol_current_id(flag));
    struct PlFlag **at = &p->flags_of_program, *f = program_flag(p, name);
    if (engine_flag(p, name) < ENGINE_FLAGS || (f && f->fixed))
        return pl_atom_permission(p, "modify", "flag", flag);
    if (!f)
        return true;
    while (*at != f)
        at = &(*at)->next;
    *at = f->next;
    arena_free(&f->store);
    return true;
}
static Atom *engine_value(Pl *p, unsigned k, Name module) {
    Name name = NULL;
    switch (k) {
    case BOUNDED: name = pl_swi(p) ? "false" : "true"; break;
    case MAX_INTEGER: return pl_integer_atom(p, INT64_MAX);
    case MIN_INTEGER: return pl_integer_atom(p, INT64_MIN);
    case ROUNDING_FUNCTION: name = "toward_zero"; break;
    case MAX_ARITY: return pl_integer_atom(p, PL_MAX_ARITY);
    case CHAR_CONVERSION: return truth_value(p, p->conversion);
    case DEBUG: return truth_value(p, p->debug);
    case UNKNOWN: name = pl_unknown_flag(p, module); break;
    case DOUBLE_QUOTES: name = p->syntax.double_quotes; break;
    case BACK_QUOTES: name = p->syntax.back_quotes; break;
    case ENCODING: name = "utf8"; break;
    case DIALECT: name = "swi"; break;
    case OPTIMISE: return truth_value(p, p->text_flags.optimise);
    case DEBUG_INFO: return truth_value(p, !p->text_flags.no_debug_info);
    case XREF: return truth_value(p, p->text_flags.xref);
    case AUTOLOAD: name = autoload_values[p->autoloads]; break;
    case ISO: return truth_value(p, p->iso);
    case PREFER_RATIONALS: return truth_value(p, p->prefer_rationals);
    case ROUNDING: name = pl_rounding_name(p->rounding); break;
    case RATIONAL_SYNTAX: name = p->syntax.natural_rationals ? "natural" : "compatibility"; break;
    case ESCAPES: return truth_value(p, !p->syntax.no_escapes);
    case UNICODE_ESCAPES: return truth_value(p, !p->short_escapes);
    case VAR_PREFIX: return truth_value(p, p->syntax.var_prefix);
    case UNICODE_ATOMS: name = p->syntax.unicode_atoms; break;
    case UNICODE_SYNTAX: name = unicode_v1_version(); break;
    case NORMALIZE_HOOK: return truth_value(p, p->normalize_hook);
    case TYPE_CHECK: name = p->type_check; break;
    case OCCURS_CHECK: name = cycle_values[p->cycles]; break;
    case MAX_INTEGER_SIZE: {
        if (p->max_integer_size <= INT64_MAX)
            return pl_integer_atom(p, (int64_t)p->max_integer_size);
        char digits[3 * sizeof(size_t) + 1];
        snprintf(digits, sizeof(digits), "%zu", p->max_integer_size);
        return made(atom_bigint(&p->run.scan->terms, digits));
    }
    }
    if (!name) {
        bool special = p->special_floats & 1u << (k - OVERFLOW);
        name = k == UNDERFLOW_ ? special ? "error" : "ignore"
               : !special      ? "error"
               : k == UNDEFINED ? "nan" : "infinity";
    }
    return pl_symbol_atom(p, name);
}
bool pl_one_of(const char *values, Name name) {
    size_t n = strlen(name);
    if (!n)
        return false;
    for (const char *s = values; (s = strstr(s, name)); s += n)
        if ((s == values || s[-1] == ' ') && (!s[n] || s[n] == ' '))
            return true;
    return false;
}
static bool set_engine_flag(Pl *p, unsigned k, Name module, Atom *flag, Atom *x) {
    const char *values = engine_flags[k].values;
    if (!*values)
        return pl_atom_permission(p, "modify", "flag", flag);
    Atom *v = pl_value(p, x);
    if (k == MAX_INTEGER_SIZE) {
        size_t n = SIZE_MAX;
        if (!pl_has(v, "infinite", 0)) {
            if (v->kind == ATOM_VAR)
                return pl_instantiation(p);
            if (!pl_count_argument(p, v, &n))
                return false;
            if (pl_is_bigint(v))
                n = strtoull(pl_exact_text(p, v, &p->scratch), NULL, 10);
        }
        p->max_integer_size = n == SIZE_MAX ? 0 : n < 1000 ? 1000 : n;
        return true;
    }
    bool boolean = values == truth_values, symbol = v->kind == ATOM_SYMBOL, on;
    if (pl_swi(p) && (boolean ? !pl_switch(p, x, &on) : !symbol))
        return !p->error && pl_atom_type(p, "atom", x);
    Name name = symbol ? pl_symbol_spelling(p, atom_symbol_current_id(v)) : NULL;
    bool ok = name ? pl_one_of(values, name) : boolean && pl_swi(p);
    if (!pl_swi(p))
        ok = ok && !pl_has(v, boolean ? "true" : "string", 0) && !pl_has(v, "false", 0);
    if (!ok)
        return pl_atom_domain(
            p, (k >= OVERFLOW && k <= ROUNDING) || !pl_swi(p) ? "flag_value" : engine_flags[k].name,
            pl_swi(p) ? v : pl_term(p, "+", flag, v));
    on = pl_truth(v) == 1;
    switch (k) {
    case CHAR_CONVERSION: p->conversion = on; break;
    case DEBUG: p->debug = on; break;
    case UNKNOWN:
        if (module && module == p->system)
            return pl_atom_permission(p, "modify", "flag", flag);
        pl_set_unknown_flag(p, module, name);
        break;
    case DOUBLE_QUOTES: p->syntax.double_quotes = name; break;
    case BACK_QUOTES: p->syntax.back_quotes = name; break;
    case OPTIMISE: p->text_flags.optimise = on; break;
    case DEBUG_INFO: p->text_flags.no_debug_info = !on; break;
    case XREF: p->text_flags.xref = on; break;
    case AUTOLOAD:
        for (uint8_t i = 0; i < sizeof(autoload_values) / sizeof(*autoload_values); i++)
            if (autoload_values[i] && !strcmp(autoload_values[i], name))
                p->autoloads = i;
        break;
    case ISO: p->iso = on; break;
    case PREFER_RATIONALS: p->prefer_rationals = on; break;
    case ROUNDING: p->rounding = pl_rounding_mode(name); break;
    case RATIONAL_SYNTAX: p->syntax.natural_rationals = pl_has(v, "natural", 0); break;
    case ESCAPES: p->syntax.no_escapes = !on; break;
    case UNICODE_ESCAPES: p->short_escapes = !on; break;
    case VAR_PREFIX: p->syntax.var_prefix = on; break;
    case UNICODE_ATOMS:
        if (!pl_unicode_policy(p, name))
            return false;
        p->syntax.unicode_atoms = name;
        break;
    case NORMALIZE_HOOK: p->normalize_hook = on; break;
    case TYPE_CHECK: p->type_check = name; break;
    case OCCURS_CHECK:
        p->cycles = pl_has(v, "error", 0) ? CETTA_CYCLE_REPORT
                    : on                  ? CETTA_CYCLE_FAIL
                                          : CETTA_CYCLE_CLOSE;
        break;
    case OVERFLOW:
    case ZERO_DIV:
    case UNDEFINED:
    case UNDERFLOW_: {
        unsigned char bit = 1u << (k - OVERFLOW);
        p->special_floats &= ~bit;
        if (pl_has(v, "error", 0) == (k == UNDERFLOW_))
            p->special_floats |= bit;
    }
    }
    return true;
}
bool pl_set_flag(Pl *p, const PlCall *call) {
    Atom *x = call->args[1];
    if (!pl_swi(p) && pl_scan_resolve(p, x)->kind == ATOM_VAR)
        return pl_instantiation(p);
    Name module;
    Atom *flag = flag_name(p, call->args[0], false, &module);
    if (!flag)
        return false;
    Name name = pl_symbol_spelling(p, atom_symbol_current_id(flag));
    unsigned k = engine_flag(p, name);
    /* The files that could load later do so now. */
    if (k == AUTOLOAD && pl_declares_files(p)) {
        Atom *v = pl_value(p, x);
        if (pl_has(v, "false", 0) || pl_has(v, "user", 0))
            return pl_run_first(p, call, "$load_declared");
    }
    if (k < ENGINE_FLAGS)
        return set_engine_flag(p, k, module, flag, x);
    if (!pl_swi(p))
        return pl_atom_domain(p, "prolog_flag", flag);
    struct PlFlag *f = program_flag(p, name);
    if (f)
        return set_flag(p, call, f, flag);
    Atom *value = pl_ordered_image(p, x);
    if (atom_has_vars(value))
        return pl_instantiation(p);
    value = made(atom_deep_copy(&p->db, converted(p, type_of(p, value), value)));
    p->flags_of_program = new_flag(p, p->flags_of_program, name, value);
    return true;
}
/* SWI has no largest and smallest integer. */
static bool has_flag(const Pl *p, unsigned k) {
    return k < (pl_swi(p) ? ENGINE_FLAGS : BACK_QUOTES) &&
           !(pl_swi(p) && (k == MAX_INTEGER || k == MIN_INTEGER)) &&
           (k != MAX_INTEGER_SIZE || p->max_integer_size);
}
/* Whether FLAG IS what VALUE says, which is not a variable. */
static bool says(Pl *p, Atom *value, const Atom *is) {
    int truth = pl_truth(pl_scan_resolve(p, value));
    return truth < 0 ? pl_atom_type(p, "bool", value) : truth == pl_truth(is);
}
static bool truth_flag(unsigned k) {
    return engine_flags[k].values == truth_values && k != XREF && k != VAR_PREFIX;
}
/* A value such as 'false' can be a member of an atom-valued flag.
 * The declaration determines the type independently of the current value. */
static Atom *flag_type_term(Pl *p, unsigned k, const struct PlFlag *f) {
    if (f)
        return type_term(p, f->type, f->choices);
    if (k == MAX_INTEGER_SIZE)
        return type_term(p, INTEGRAL, NULL);
    bool boolean = k == BOUNDED || (engine_flags[k].values == truth_values && k != VAR_PREFIX);
    return type_term(p, boolean ? BOOLEAN : ATOM, NULL);
}
static Atom *flag_access(Pl *p, unsigned k, const struct PlFlag *f) {
    bool fixed = f ? f->fixed : !*engine_flags[k].values;
    return pl_symbol_atom(p, fixed ? "read" : "write");
}
static void flag_answer(Pl *p, const PlCall *call, PlAnswers *found, unsigned k,
                        const struct PlFlag *f, Atom *value) {
    Atom *row[5] = {pl_symbol_atom(p, f ? f->name : engine_flags[k].name), value};
    if (call->signature->arity == 5) {
        row[2] = pl_symbol_atom(p, "global");
        row[3] = flag_access(p, k, f);
        row[4] = flag_type_term(p, k, f);
    }
    pl_answer_row(call, found, row);
}
/* current_prolog_flag/2 and the SWI query with scope, access and type.
 * The scope is supplied on enumeration and left alone on named lookup. */
bool pl_current_flags(Pl *p, const PlCall *call) {
    Name module;
    Atom *flag = flag_name(p, call->args[0], true, &module), *value = call->args[1];
    if (!flag)
        return false;
    /* What is asked about the engine's switches is what they say. */
    const Atom *given = pl_scan_resolve(p, value);
    int truth = pl_swi(p) && given->kind != ATOM_VAR ? pl_truth(given) : -1;
    if (flag->kind == ATOM_SYMBOL) {
        Name name = pl_symbol_spelling(p, atom_symbol_current_id(flag));
        unsigned k = engine_flag(p, name);
        const struct PlFlag *f = NULL;
        if (!has_flag(p, k)) {
            if (!pl_swi(p))
                return pl_atom_domain(p, "prolog_flag", flag);
            if (!(f = program_flag(p, name)))
                return false;
        }
        bool boolean = f ? f->truth : pl_swi(p) && truth_flag(k);
        Atom *is = f ? pl_own_image(p, f->value) : engine_value(p, k, module);
        if (!(boolean && given->kind != ATOM_VAR ? says(p, value, is) : meet(p, value, is)))
            return false;
        return call->signature->arity == 2 ||
               (meet(p, call->args[3], flag_access(p, k, f)) &&
                meet(p, call->args[4], flag_type_term(p, k, f)));
    }
    PlCall behind = *call;
    Atom *args[5] = {flag, value};
    if (call->signature->arity == 5)
        memcpy(args + 2, call->args + 2, 3 * sizeof(*args));
    behind.args = args;
    PlAnswers found = {0};
    for (unsigned k = 0; k < ENGINE_FLAGS; k++)
        if (has_flag(p, k)) {
            Atom *is = engine_value(p, k, module);
            if (truth >= 0 && truth_flag(k) && truth == pl_truth(is))
                is = NULL;
            flag_answer(p, &behind, &found, k, NULL, is);
        }
    for (struct PlFlag *f = pl_swi(p) ? program_flags(p) : NULL; f; f = f->next) {
        bool same = f->truth && truth >= 0 && truth == pl_truth(f->value);
        flag_answer(p, &behind, &found, ENGINE_FLAGS, f, same ? NULL : pl_own_image(p, f->value));
    }
    return pl_answers(p, &behind, &found);
}
/* The predicates that a question is about: of this name and with so many
 * arguments, where these are known, and of these MODULES. If it asks for ANY
 * module, that is a part of the answer. The indicators of grammar rules count
 * EXTRA arguments less. */
typedef struct {
    Pl *p;
    PlCall call;
    Name name;
    int64_t arity;
    unsigned extra;
    bool any;
    PlModules modules;
    PlAnswers found;
} Indicators;
static void add_indicator(Indicators *all, Name module, Name name, unsigned arity) {
    Pl *p = all->p;
    if ((all->name && all->name != name) || (all->arity >= 0 && all->arity != arity) ||
        arity < all->extra)
        return;
    Atom *id = pl_term(p, all->extra ? "//" : "/", pl_symbol_atom(p, name),
                       pl_integer_atom(p, arity - all->extra));
    pl_answer(p, &all->call, &all->found,
              all->any ? pl_term(p, ":", pl_module_atom(p, module), id) : id, NULL, NULL);
}
/* A built-in belongs to the module system, which can have an entry for it. */
static void add_builtin(void *data, Name name, unsigned arity) {
    Indicators *all = data;
    Name system = all->p->system;
    const Pred *entry = pl_pred_in(all->p, system, name, arity, false);
    if (!(entry && entry->defined))
        add_indicator(all, system, name, arity);
}
/* current_predicate(?Indicator). An indicator without a module is sought in the
 * module that asks and in those that it inherits from. */
bool pl_current_predicates(Pl *p, const PlCall *call) {
    PlQualified q = pl_qualified(call->args[0]);
    Atom *module = NULL;
    for (Atom *m; pl_swi(p) && (m = pl_next_module(p, &q)); module = m)
        if (m->kind != ATOM_VAR && m->kind != ATOM_SYMBOL)
            return pl_atom_type(p, "atom", m);
    Atom *x = pl_value(p, q.value), *whole = pl_swi(p) ? call->args[0] : x;
    Indicators all = {.p = p, .call = *call, .arity = -1, .any = module && module->kind == ATOM_VAR};
    Atom *subject[] = {all.any ? q.pair : x};
    all.call.args = subject;
    Name from = !module ? call->module : all.any ? NULL : pl_module_name(p, module);
    if (x->kind != ATOM_VAR) {
        if (pl_swi(p) && pl_has(x, "//", 2))
            all.extra = 2;
        else if (!pl_has(x, "/", 2))
            return pl_atom_type(p, "predicate_indicator", whole);
        Atom *name = pl_part(p, x, 0), *arity = pl_part(p, x, 1);
        if (pl_swi(p) && pl_is_int64(arity) && arity->ground.ival < 0 &&
            arity->ground.ival >= INT_MIN)
            return pl_atom_domain(p, "not_less_than_zero", arity);
        if ((name->kind != ATOM_VAR && name->kind != ATOM_SYMBOL) ||
            (arity->kind != ATOM_VAR && (!pl_is_int64(arity) || arity->ground.ival < 0)))
            return pl_atom_type(p, "predicate_indicator", whole);
        if (name->kind == ATOM_SYMBOL)
            all.name = pl_symbol_spelling(p, atom_symbol_current_id(name));
        if (arity->kind != ATOM_VAR) {
            if (arity->ground.ival > PL_MAX_ARITY - all.extra)
                return false;
            all.arity = arity->ground.ival + all.extra;
        }
    }
    unsigned arity = (unsigned)all.arity;
    bool known = all.name && all.arity >= 0;
    if (module && !all.any && !pl_module_exists(p, from))
        return false;
    if (known && !all.any) {
        Pred *pred = pl_lookup_procedure(p, from, all.name, arity),
             *entry = pl_own_pred(p, from, all.name, arity);
        return (pred && pred->defined) ||
               (pl_swi(p) && (pl_reserved(p, all.name, arity) ||
                              pl_library_builtin(p, all.name, arity))) ||
               (entry && pl_effective_pred(entry)->promised);
    }
    if (module)
        PUSH_TEMP(all.modules.items, all.modules.count, all.modules.room, from);
    else
        pl_modules_in_view(p, from, &all.modules);
    for (Pred *pred = p->predicates.first; pred; pred = pred->later)
        if (pl_effective_pred(pred)->defined && (all.any || pl_among(&all.modules, pred->module)))
            add_indicator(&all, pred->module, pred->name, pred->arity);
    if (pl_swi(p) && (all.any || pl_among(&all.modules, p->system))) {
        Name name;
        for (uint32_t at = 0; pl_next_builtin(p, &at, &name, &arity);)
            add_builtin(&all, name, arity);
        pl_each_library_predicate(p, false, add_builtin, &all);
    }
    pl_drop(all.modules.items);
    return pl_answers(p, &all.call, &all.found);
}
/* current_op(?Priority, ?Type, ?Name) */
bool pl_current_operators(Pl *p, const PlCall *call) {
    Atom *priority = pl_value(p, call->args[0]), *type = pl_value(p, call->args[1]);
    bool any = priority->kind == ATOM_VAR;
    int64_t height = pl_is_int64(priority) ? priority->ground.ival : 0;
    if (!any && !p->strict && !pl_int_argument(p, priority, &height))
        return false;
    if (!any && (height < (p->strict || pl_swi(p) ? 1 : 0) || height > 1200))
        return pl_atom_domain(p, "operator_priority", priority);
    Name spec;
    if (p->strict && type->kind != ATOM_VAR && type->kind != ATOM_SYMBOL)
        return pl_atom_domain(p, "operator_specifier", type);
    if (!pl_specifier(p, type, &spec))
        return false;
    Name module = pl_syntax_module(p);
    Atom *x = pl_of_module(p, call->args[2], &module);
    if (x->kind != ATOM_VAR && x->kind != ATOM_SYMBOL)
        return !(pl_swi(p) && cetta_term_is_nil(x, p->lists)) && pl_atom_type(p, "atom", x);
    Name name = x->kind == ATOM_SYMBOL ? pl_symbol_spelling(p, atom_symbol_current_id(x)) : NULL;
    PlCall behind = *call;
    Atom *args[] = {priority, type, x};
    behind.args = args;
    PlAnswers found = {0};
    for (Operator *op = p->ops; op; op = op->next)
        if (op->priority > 0 && (!name || op->name == name) && (!spec || op->spec == spec) &&
            (any || op->priority == height) && pl_operator(p, module, op->name, op->kind) == op)
            pl_answer(p, &behind, &found, any ? pl_integer_atom(p, op->priority) : NULL,
                      spec ? NULL : pl_symbol_atom(p, op->spec),
                      name ? NULL : pl_symbol_atom(p, op->name));
    return pl_answers(p, &behind, &found);
}
/* char_conversion(+From, +To) */
bool pl_convert_character(Pl *p, const PlCall *call) {
    uint32_t from, to;
    if (!pl_given_character(p, call->args[0], &from) ||
        !pl_given_character(p, call->args[1], &to))
        return false;
    Conversion **slot = &p->conversions;
    while (*slot && (*slot)->from != (int)from)
        slot = &(*slot)->next;
    if (!*slot) {
        if (from == to)
            return true;
        *slot = pl_alloc(&p->db, sizeof(**slot));
        (*slot)->from = (int)from;
    }
    (*slot)->to = (int)to;
    return true;
}
static void add_conversion(Pl *p, const PlCall *call, PlAnswers *found, const uint32_t *given,
                           uint32_t from, uint32_t to) {
    if ((given[0] == UINT32_MAX || given[0] == from) && (given[1] == UINT32_MAX || given[1] == to))
        pl_answer(p, call, found, given[0] == from ? NULL : pl_character_atom(p, from),
                  given[1] == to ? NULL : pl_character_atom(p, to), NULL);
}
/* current_char_conversion(?From, ?To). In the SWI profile a character that
 * stands for itself counts, too. */
bool pl_current_conversions(Pl *p, const PlCall *call) {
    uint32_t given[] = {UINT32_MAX, UINT32_MAX};
    for (int i = 0; i < 2; i++)
        if (pl_scan_resolve(p, call->args[i])->kind != ATOM_VAR &&
            !pl_given_character(p, call->args[i], &given[i]))
            return false;
    PlAnswers found = {0};
    for (const Conversion *c = p->conversions; c; c = c->next)
        if (pl_swi(p) || c->from != c->to)
            add_conversion(p, call, &found, given, (uint32_t)c->from, (uint32_t)c->to);
    bool any = given[0] == UINT32_MAX;
    for (uint32_t c = any ? 0 : given[0], end = any ? 256 : c + 1; pl_swi(p) && c < end; c++) {
        const Conversion *other = p->conversions;
        while (other && other->from != (int)c)
            other = other->next;
        if (!other)
            add_conversion(p, call, &found, given, c, c);
    }
    return pl_answers(p, call, &found);
}
