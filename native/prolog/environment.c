#define _DEFAULT_SOURCE /* tm_gmtoff */
#include <float.h>
#include <limits.h>
#include <time.h>
#include <unistd.h>
#if defined(__linux__)
#include <sys/syscall.h>
#elif defined(__APPLE__)
#include <pthread.h>
#endif
#include "streams.h"
#include "src/library.h"
#include "native/unicode_class_v1.h"
#include "swi_term_hash.h"

int64_t pl_system_thread_id(void) {
#if defined(__linux__) && defined(SYS_gettid)
    return (int64_t)syscall(SYS_gettid);
#elif defined(__APPLE__)
    uint64_t id;
    return pthread_threadid_np(NULL, &id) == 0 ? (int64_t)id : 0;
#else
    return 0;
#endif
}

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
    SANDBOXED_LOAD,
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
    VAR_TAG,
    TYPE_CHECK,
    OCCURS_CHECK,
    MAX_INTEGER_SIZE,
    UNICODE_ATOMS,
    UNICODE_SYNTAX,
    NORMALIZE_HOOK,
    SYSTEM_THREAD_ID,
    THREADS,
    GC_THREAD,
    AGC_MARGIN,
    STACK_LIMIT,
    PROTECT_STATIC_CODE,
    QUASI_QUOTATIONS,
    DOTTED_ATOMS,
    VARIABLE_FUNCTORS,
    WRITE_ATTRIBUTES,
    UNKNOWN_OPTION,
    TABLE_INCREMENTAL,
    TABLE_SHARED,
    TABLE_SUBSUMPTIVE,
    TABLE_MONOTONIC,
    INCOMPARABLE,
    MAX_RATIONAL_SIZE,
    LARGE_RATIONAL,
    HEARTBEAT,
    AMBIGUOUS_PAIR,
    TOPLEVEL_THREAD,
    DEBUG_ON_INTERRUPT,
    ENGINE_FLAGS
};
_Static_assert(ENGINE_FLAGS <= 64, "enumeration of private settings");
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
    [SANDBOXED_LOAD] = {"sandboxed_load", truth_values},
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
    [VAR_PREFIX] = {"var_prefix", "atom"},
    [VAR_TAG] = {"var_tag", "dict attvar # warning error"},
    [TYPE_CHECK] = {"stream_type_check", "loose true false"},
    [OCCURS_CHECK] = {"occurs_check", "false true error"},
    [MAX_INTEGER_SIZE] = {"max_integer_size", "integer"},
    [UNICODE_ATOMS] = {"unicode_atoms", "accept reject error nfc"},
    [UNICODE_SYNTAX] = {"unicode_syntax_version", ""},
    [NORMALIZE_HOOK] = {"atom_normalize_hook", truth_values},
    [SYSTEM_THREAD_ID] = {"system_thread_id", ""},
    [THREADS] = {"threads", truth_values},
    [GC_THREAD] = {"gc_thread", truth_values},
    [AGC_MARGIN] = {"agc_margin", "integer"},
    [STACK_LIMIT] = {"stack_limit", "integer"},
    [PROTECT_STATIC_CODE] = {"protect_static_code", truth_values},
    [QUASI_QUOTATIONS] = {"quasi_quotations", truth_values},
    [DOTTED_ATOMS] = {"allow_dot_in_atom", truth_values},
    [VARIABLE_FUNCTORS] = {"allow_variable_name_as_functor", truth_values},
    [WRITE_ATTRIBUTES] = {"write_attributes", "ignore dots write portray"},
    [UNKNOWN_OPTION] = {"unknown_option", "ignore warning error"},
    [TABLE_INCREMENTAL] = {"table_incremental", truth_values},
    [TABLE_SHARED] = {"table_shared", truth_values},
    [TABLE_SUBSUMPTIVE] = {"table_subsumptive", truth_values},
    [TABLE_MONOTONIC] = {"table_monotonic", "eager lazy"},
    [INCOMPARABLE] = {"incomparable", "arbitrary error"},
    [MAX_RATIONAL_SIZE] = {"max_rational_size", "integer"},
    [LARGE_RATIONAL] = {"max_rational_size_action", "error float"},
    [HEARTBEAT] = {"heartbeat", "integer"},
    [AMBIGUOUS_PAIR] = {"error_ambiguous_stream_pair", "true false"},
    [TOPLEVEL_THREAD] = {"toplevel_thread", truth_values},
    [DEBUG_ON_INTERRUPT] = {"debug_on_interrupt", truth_values},
};
/* What these flags say about tables whose declaration does not. */
static const unsigned char table_defaults[ENGINE_FLAGS] = {
    [TABLE_INCREMENTAL] = PL_INCREMENTAL,
    [TABLE_SHARED] = PL_SHARED,
    [TABLE_SUBSUMPTIVE] = PL_SUBSUMPTIVE,
    [TABLE_MONOTONIC] = PL_LAZY,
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
    size_t shares; /* zero for a program declaration, positive for a local binding */
    bool fixed, shared;
    bool truth;    /* asked about, it understands on, off, 0 and 1 as well */
    Atom *choices; /* the values of the type oneof(List) */
    Atom *value;
    CettaAnswerStorage *store; /* the immutable value and any type choices */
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
    {"engines", "true", .truth = true},
    {"epilog", "false"},
    {"file_name_case_handling", "case_sensitive"},
    {"file_name_variables", "false", .truth = true},
    {"fileerrors", "true", .truth = true},
    {"float_max", .fixed = true, .real = DBL_MAX},
    {"float_min", .fixed = true, .real = DBL_MIN},
    {"float_max_integer", .fixed = true, .real = 9007199254740992.0},
    {"float_min_integer", .fixed = true, .real = -9007199254740992.0},
    {"gc", "true", .truth = true},
    {"large_files", "true", true},
    {"last_call_optimisation", "true", .truth = true},
    {"max_char_code", .fixed = true, .integer = 0x10ffff},
    {"max_answers_for_subgoal_action", "error"},
    {"max_incomplete_subgoals_action", "error"},
    {"max_scc_subgoals_action", "error"},
    {"max_table_answer_size_action", "error"},
    {"max_table_subgoal_size_action", "error"},
    {"max_procedure_arity", .fixed = true, .integer = PL_MAX_ARITY},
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
    {"rationals", "true", true},
    {"report_error", "true", .truth = true},
#if defined(__APPLE__)
    {"shared_object_extension", "dylib", true},
    {"shared_object_search_path", "DYLD_LIBRARY_PATH", true},
#else
    {"shared_object_extension", "so", true},
    {"shared_object_search_path", "LD_LIBRARY_PATH", true},
#endif
    {"shared_table_space", .integer = PL_STACK_LIMIT},
    {"source", "false"},
    {"halt_grace_time", .real = 1.0},
    {"signals", "true", true, true},
    {"source_search_working_directory", "true"},
    {"table_space", .integer = PL_STACK_LIMIT},
    {"theme", "default"},
    {"toplevel_extra_white_line", "true"},
    {"toplevel_list_wfs_residual_program", "true"},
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
    Atom *dot = pl_require_atom(atom_symbol_canonical(p->lists.cell));
    Atom *list = pl_require_atom(cetta_term_nil(&p->db, p->lists));
    while (n--) {
        Atom *value = options[n].atom ? pl_symbol_atom(p, options[n].atom)
                                      : pl_require_atom(atom_int(&p->db, options[n].integer));
        value = pl_require_atom(atom_expr2(&p->db, pl_symbol_atom(p, options[n].name), value));
        list = pl_require_atom(atom_expr3(&p->db, dot, value, list));
    }
    return list;
}
static Atom *arguments(Pl *p, int first) {
    Atom *dot = pl_require_atom(atom_symbol_canonical(p->lists.cell));
    Atom *list = pl_require_atom(cetta_term_nil(&p->db, p->lists));
    for (int i = p->argc; i > first; --i)
        list = pl_require_atom(atom_expr3(&p->db, dot, pl_symbol_atom(p, p->argv[i - 1]), list));
    return list;
}
static struct PlFlag *program_flags(Pl *p) {
    if (p->flags_of_program)
        return p->flags_of_program;
    Arena *pool = &p->db;
    struct PlFlag *flags = NULL;
    for (size_t i = 0; i < sizeof(initial_flags) / sizeof(*initial_flags); i++) {
        Atom *value = initial_flags[i].atom        ? pl_symbol_atom(p, initial_flags[i].atom)
                      : initial_flags[i].real != 0 ? pl_require_atom(atom_float(pool, initial_flags[i].real))
                                                   : pl_require_atom(atom_int(pool, initial_flags[i].integer));
        flags = new_flag(p, flags, intern(p, initial_flags[i].name), value);
        flags->fixed = initial_flags[i].fixed;
        flags->truth = initial_flags[i].truth;
        flags->shared = !strcmp(initial_flags[i].name, "theme");
    }
    Atom *dot = pl_require_atom(atom_symbol_canonical(p->lists.cell));
    Atom *none = pl_require_atom(cetta_term_nil(pool, p->lists));
    Atom *version[] = {pl_symbol_atom(p, "swi"), pl_require_atom(atom_int(pool, 10)),
                       pl_require_atom(atom_int(pool, 1)), pl_require_atom(atom_int(pool, 21)), none};
    flags = new_flag(p, flags, intern(p, "version_data"), pl_require_atom(atom_expr(pool, version, 5)));
    flags->fixed = true;
    flags = new_flag(p, flags, intern(p, "message_context"),
                     pl_require_atom(atom_expr3(pool, dot, pl_symbol_atom(p, "thread"), none)));
    static const WriteOption answers[] = {{"quoted", "true"}, {"portray", "true"},
                                          {"max_depth", .integer = 10}, {"spacing", "next_argument"}},
                             printed[] = {{"portray", "true"}, {"quoted", "true"}, {"numbervars", "true"}},
                             traced[] = {{"quoted", "true"}, {"portray", "true"},
                                         {"max_depth", .integer = 10}, {"attributes", "portray"},
                                         {"spacing", "next_argument"}};
    flags = term_flag(p, flags, "answer_write_options", write_options(p, answers, 4), false);
    flags = term_flag(p, flags, "print_write_options", write_options(p, printed, 3), false);
    flags = term_flag(p, flags, "debugger_write_options", write_options(p, traced, 5), false);
    flags = new_flag(p, flags, intern(p, "message_language"), pl_message_language(p));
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
        flags = new_flag(p, flags, intern(p, "timezone"), pl_require_atom(atom_int(pool, west)));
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
    flags = new_flag(p, flags, intern(p, "pid"), pl_require_atom(atom_int(pool, getpid())));
    flags->fixed = true;
    flags = new_flag(p, flags, intern(p, "cpu_count"),
                     pl_require_atom(atom_int(pool, sysconf(_SC_NPROCESSORS_ONLN))));
    return p->flags_of_program = flags;
}
static void release_value(struct PlFlag *f) {
    if (f->store)
        cetta_answer_storage_release(f->store);
}
void pl_free_flags(Pl *p) {
    for (struct PlFlag *f = p->flags_of_program; f; f = f->next)
        release_value(f);
}

/* Fork in constant time. Each local binding owns a share of its tail.
 * Only an update through a shared prefix needs any path copying, and
 * the value arenas themselves remain immutable. */
void pl_retain_flags(struct PlFlag *f) {
    if (f)
        ++f->shares;
}
void pl_drop_flags(struct PlFlag **slot) {
    struct PlFlag *f = *slot;
    *slot = NULL;
    while (f && !--f->shares) {
        struct PlFlag *next = f->next;
        release_value(f);
        free(f);
        f = next;
    }
}
void pl_flag_owners(const struct PlFlag *f, ArenaOwnerVisit visit, void *context) {
    for (; f && f->shares == 1; f = f->next)
        if (f->store->shares == 1)
            arena_visit_retained_owners(&f->store->arena, visit, context);
}

static struct PlFlag *named_flag(struct PlFlag *f, Name name) {
    while (f && f->name != name)
        f = f->next;
    return f;
}
static struct PlFlag *program_flag(Pl *p, Name name) {
    struct PlFlag *local = named_flag(p->local_flags, name);
    return local ? local : named_flag(program_flags(p), name);
}

bool pl_is_flag_true(Pl *p, const char *name) {
    const struct PlFlag *f = p->flags_of_program ? program_flag(p, intern(p, name)) : NULL;
    return f && f->value && atom_is_symbol(f->value, "true");
}

static struct PlFlag **own_binding(Pl *p, Name name) {
    struct PlFlag **at = &p->local_flags;
    while (*at) {
        struct PlFlag *f = *at;
        if (f->shares > 1) {
            struct PlFlag *copy = malloc(sizeof(*copy));
            if (!copy)
                pl_exhausted();
            *copy = *f;
            copy->shares = 1;
            pl_retain_flags(copy->next);
            cetta_answer_storage_retain(copy->store);
            --f->shares;
            *at = copy;
        }
        if (f->name == name)
            break;
        at = &(*at)->next;
    }
    return at;
}

typedef enum { UPDATE, DECLARE, LOCAL, SHARED, PUSH } FlagWrite;
static bool private_write(const Pl *p, FlagWrite how) {
    return how == LOCAL || how == PUSH ||
           (how == UPDATE && (p->last_task > 1 || p->groups));
}

/* The provider is shared. Only the execution that loaded it changes
 * its flag. A nested reader borrows this execution's settings. */
void pl_normalizer_installed(Pl *p) {
    p->normalize_hook = true;
    if (private_write(p, UPDATE))
        p->private_settings |= UINT64_C(1) << NORMALIZE_HOOK;
}

/* A declaration also updates the program default unless explicitly
 * local. A later assignment normally changes just the current view.
 * Finish all fallible work before publishing either binding. */
static void save_flag(Pl *p, struct PlFlag f, FlagWrite how) {
    bool local = f.shares || (!f.shared && private_write(p, how));
    bool publish = !local || how == DECLARE || how == SHARED;
    struct PlFlag *global = publish ? named_flag(p->flags_of_program, f.name) : NULL;
    struct PlFlag *binding = f.shares ? *own_binding(p, f.name) : NULL;
    struct PlFlag *decl = global;
    if (publish && !decl)
        decl = pl_alloc(&p->db, sizeof(*decl));
    CettaAnswerStorage *store = cetta_answer_storage_new(&p->records);
    if (!store)
        pl_exhausted();
    bool choices = f.choices != NULL;
    f.value = atom_deep_copy(&store->arena, f.value);
    if (choices)
        f.choices = atom_deep_copy(&store->arena, f.choices);
    if (!f.value || (choices && !f.choices)) {
        cetta_answer_storage_release(store);
        pl_exhausted();
    }
    f.store = store;
    if (local) {
        if (binding) {
            f.next = binding->next;
            release_value(binding);
        } else {
            binding = malloc(sizeof(*binding));
            if (!binding) {
                cetta_answer_storage_release(store);
                pl_exhausted();
            }
            f.next = p->local_flags;
            p->local_flags = binding;
        }
        f.shares = 1;
        *binding = f;
    }
    if (publish) {
        if (local)
            cetta_answer_storage_retain(store);
        f.shares = 0;
        f.shared = how == SHARED || (global && global->shared);
        f.next = global ? global->next : p->flags_of_program;
        if (global)
            release_value(global);
        else
            p->flags_of_program = decl;
        *decl = f;
    }
}
/* What the program's flag NAME is, if that is an atom. */
Name pl_flag_atom(Pl *p, const char *name) {
    const struct PlFlag *f = program_flag(p, intern(p, name));
    return f && f->value->kind == ATOM_SYMBOL ? pl_symbol_spelling(p, atom_symbol_current_id(f->value)) : NULL;
}
uint64_t pl_table_limit(Pl *p, const char *name) {
    if (!p->table_limits_set)
        return 0;
    const struct PlFlag *f = program_flag(p, intern(p, name));
    return f && pl_is_int64(f->value) && f->value->ground.ival >= 0
               ? (uint64_t)f->value->ground.ival + 1 : 0;
}

/* Numeric tripwires are absent until first set, and while they are infinite. The
 * corresponding action exists even when there is no bound. */
static Atom *restraint_value(Pl *p, Name name, Atom *arg) {
    static const char *const keys[] = {"max_answers_for_subgoal", "max_table_answer_size",
        "max_table_subgoal_size", "max_incomplete_subgoals", "max_scc_subgoals"};
    for (size_t i = 0; i < sizeof(keys) / sizeof(*keys); ++i) {
        size_t n = strlen(keys[i]);
        if (strncmp(name, keys[i], n))
            continue;
        Atom *v = pl_value(p, arg);
        if (!name[n]) {
            size_t limit;
            if (pl_has(v, "infinite", 0))
                return v;
            if (!pl_count_argument(p, v, &limit))
                return NULL;
            p->table_limits_set = true;
            return v;
        }
        if (strcmp(name + n, "_action"))
            continue;
        if (v->kind != ATOM_SYMBOL) {
            pl_atom_type(p, "atom", v);
            return NULL;
        }
        if (pl_has(v, "error", 0) || pl_has(v, "warning", 0) || pl_has(v, "suspend", 0) ||
            (i == 1 && pl_has(v, "fail", 0)) || (i == 2 && pl_has(v, "abstract", 0)))
            return v;
        if (i < 2 && (pl_has(v, "bounded_rationality", 0) || pl_has(v, "complete_soundly", 0)))
            return pl_symbol_atom(p, "bounded_rationality");
        pl_atom_domain(p, "restraint_action", v);
        return NULL;
    }
    return arg;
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
static bool set_flag(Pl *p, const PlCall *call, struct PlFlag *f, Atom *flag, FlagWrite how) {
    if (how == PUSH && f->shared)
        return pl_atom_permission(p, "push", "prolog_flag", flag);
    if (f->fixed)
        return pl_atom_permission(p, "modify", "flag", flag);
    Atom *value = typed(p, f->type, f->choices, call->args[1]);
    if (!value)
        return false;
    if (!call->goal->asked && !strcmp(f->name, "theme") && pl_compare_active(p, f->value, value))
        return pl_run_before(p, call, pl_term(p, "$theme", value));
    struct PlFlag next = *f;
    next.value = value;
    save_flag(p, next, how);
    return true;
}
static bool set_engine_flag(Pl *p, unsigned k, Name module, Atom *flag, Atom *x);
static bool set_option(Pl *p, unsigned k, Name module, Atom *flag, Atom *x, FlagWrite how) {
    if (!set_engine_flag(p, k, module, flag, x))
        return false;
    if (k != MAX_INTEGER_SIZE && k != THREADS && k != PROTECT_STATIC_CODE && private_write(p, how))
        p->private_settings |= UINT64_C(1) << k;
    return true;
}
/* create_prolog_flag(+Name, +Value, +Options). keep(true) preserves a
 * preset value if it can be converted to the declared type. */
bool pl_create_flag(Pl *p, const PlCall *call) {
    Name module;
    Atom *flag = flag_name(p, call->args[0], false, &module), *x = call->args[1];
    if (!flag)
        return false;
    bool fixed = false, keep = false, declared = false, local = false, shared = false;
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
        } else if (!strcmp(name, "local")) {
            if (!pl_switch(p, v, &local))
                return false;
        } else if (!strcmp(name, "shared")) {
            if (!pl_switch(p, v, &shared))
                return false;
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
    if (local && shared)
        return pl_atom_domain(p, "prolog_flag_option", call->args[2]);
    FlagWrite how = local ? LOCAL : shared ? SHARED : DECLARE;
    name = pl_symbol_spelling(p, atom_symbol_current_id(flag));
    unsigned k = engine_flag(p, name);
    if (k < ENGINE_FLAGS)
        return set_option(p, k, module, flag, x, how);
    struct PlFlag *f = program_flag(p, name);
    if (f && (!keep || f->fixed))
        return set_flag(p, call, f, flag, how);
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
    if (!declared)
        value = converted(p, type = type_of(p, value), value);
    struct PlFlag next = {.name = name, .type = type, .choices = choices, .value = value,
                          .fixed = fixed, .shares = f ? f->shares : 0, .shared = f && f->shared};
    save_flag(p, next, how);
    return true;
}
static void drop_flag(Pl *p, struct PlFlag *f) {
    struct PlFlag **at = &p->flags_of_program;
    if (f->shares) {
        at = own_binding(p, f->name);
        f = *at;
    } else {
        while (*at != f)
            at = &(*at)->next;
    }
    *at = f->next;
    release_value(f);
    if (f->shares)
        free(f);
}
/* '$remove_flag'(+Name): the end of a flag that a program has made. */
bool pl_remove_flag(Pl *p, const PlCall *call) {
    Name module;
    Atom *flag = flag_name(p, call->args[0], false, &module);
    if (!flag)
        return false;
    Name name = pl_symbol_spelling(p, atom_symbol_current_id(flag));
    struct PlFlag *f = program_flag(p, name);
    if (engine_flag(p, name) < ENGINE_FLAGS || (f && f->fixed))
        return pl_atom_permission(p, "modify", "flag", flag);
    if (f)
        drop_flag(p, f);
    return true;
}
static Atom *engine_value(Pl *p, unsigned k, Name module) {
    Name name = NULL;
    switch (k) {
    case BOUNDED: name = "false"; break;
    case ROUNDING_FUNCTION: name = "toward_zero"; break;
    case MAX_ARITY: name = "unbounded"; break;
    case CHAR_CONVERSION: return truth_value(p, p->conversion);
    case DEBUG: return truth_value(p, p->run.profiled ? p->run.debugged : p->debug);
    case UNKNOWN: name = pl_unknown_flag(p, module); break;
    case DOUBLE_QUOTES: name = pl_module_syntax(p, module)->double_quotes; break;
    case BACK_QUOTES: name = pl_module_syntax(p, module)->back_quotes; break;
    case VAR_TAG: name = pl_module_syntax(p, module)->var_tag; break;
    case ENCODING: name = "utf8"; break;
    case DIALECT: name = "swi"; break;
    case OPTIMISE: return truth_value(p, p->text_flags.optimise);
    case DEBUG_INFO: return truth_value(p, !p->text_flags.no_debug_info);
    case XREF: return truth_value(p, p->text_flags.xref);
    case SANDBOXED_LOAD: return truth_value(p, p->text_flags.sandboxed);
    case AUTOLOAD: name = autoload_values[p->autoloads]; break;
    case ISO: return truth_value(p, p->iso);
    case PREFER_RATIONALS: return truth_value(p, p->prefer_rationals);
    case ROUNDING: name = pl_rounding_name(p->rounding); break;
    case RATIONAL_SYNTAX: name = pl_module_syntax(p, module)->natural_rationals ? "natural" : "compatibility"; break;
    case ESCAPES: return truth_value(p, !pl_module_syntax(p, module)->no_escapes);
    case UNICODE_ESCAPES: return truth_value(p, !p->short_escapes);
    case VAR_PREFIX: {
        char prefix = pl_module_syntax(p, module)->var_prefix;
        return pl_symbol_atom(p, prefix ? (char[]){prefix, 0} : "false");
    }
    case UNICODE_ATOMS: name = p->unicode_atoms; break;
    case UNICODE_SYNTAX: name = unicode_v1_version(); break;
    case NORMALIZE_HOOK: return truth_value(p, p->normalize_hook);
    case QUASI_QUOTATIONS: return truth_value(p, !p->no_quasi_quotations);
    case DOTTED_ATOMS: return truth_value(p, p->dotted_atoms);
    case VARIABLE_FUNCTORS: return truth_value(p, p->variable_functors);
    case WRITE_ATTRIBUTES: name = p->write_attributes ? p->write_attributes : "ignore"; break;
    case UNKNOWN_OPTION: name = p->unknown_option; break;
    case TABLE_INCREMENTAL:
    case TABLE_SHARED:
    case TABLE_SUBSUMPTIVE: return truth_value(p, p->table_defaults & table_defaults[k]);
    case TABLE_MONOTONIC: name = p->table_defaults & PL_LAZY ? "lazy" : "eager"; break;
    case INCOMPARABLE: name = p->needs_order ? "error" : "arbitrary"; break;
    case MAX_RATIONAL_SIZE: return pl_size_atom(p, p->ratio_room - 1);
    case LARGE_RATIONAL: name = p->large_ratios_float ? "float" : "error"; break;
    case HEARTBEAT: return pl_size_atom(p, p->heartbeat);
    case AMBIGUOUS_PAIR: name = p->pairs_refused ? "true" : "false"; break;
    case TOPLEVEL_THREAD: name = p->prompts_here ? "true" : "false"; break;
    case DEBUG_ON_INTERRUPT: name = pl_debugs_interrupt(p) ? "true" : "false"; break;
    case SYSTEM_THREAD_ID: return pl_integer_atom(p, pl_system_thread_id());
    case THREADS: return truth_value(p, p->threading == PL_THREAD_ENABLED);
    case GC_THREAD: return truth_value(p, p->gc_thread);
    case AGC_MARGIN: return pl_size_atom(p, p->agc_margin);
    case PROTECT_STATIC_CODE: return truth_value(p, p->protect_static_code);
    case STACK_LIMIT: return pl_size_atom(p, p->requested_stack);
    case TYPE_CHECK: name = p->type_check; break;
    case OCCURS_CHECK: name = cycle_values[p->cycles]; break;
    case MAX_INTEGER_SIZE: return pl_size_atom(p, p->max_integer_size);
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
    if (k == VAR_PREFIX) {
        char prefix;
        if (!pl_var_prefix(p, v, &prefix))
            return false;
        pl_module_syntax(p, module)->var_prefix = prefix;
        return true;
    }
    if (k == STACK_LIMIT) {
        Atom *value = typed(p, INTEGRAL, NULL, x);
        if (!value)
            return false;
        if (pl_compare_active(p, value, pl_integer_atom(p, 0)) < 0)
            return pl_atom_domain(p, "not_less_than_zero", value);
        enum { LEAST = 1 << 14 };
        if (pl_is_int64(value) && value->ground.ival < LEAST)
            return pl_atom_permission(p, "limit", "stacks", value);
        size_t most;
        pl_size_argument(p, value, &most);
        pl_set_stack_limit(p, most);
        if (p->run.scan)
            pl_ask_collection(p);
        return true;
    }
    if (k == AGC_MARGIN) {
        size_t margin;
        if (!pl_size_argument(p, v, &margin))
            return false;
        p->agc_margin = margin;
        return true;
    }
    if (k == MAX_INTEGER_SIZE) {
        size_t n = SIZE_MAX;
        if (!pl_has(v, "infinite", 0) && !pl_size_argument(p, v, &n))
            return false;
        p->max_integer_size = n == SIZE_MAX ? 0 : n < 1000 ? 1000 : n;
        return true;
    }
    if (k == HEARTBEAT) {
        size_t n;
        if (!pl_size_argument(p, v, &n))
            return false;
        p->heartbeat = n;
        return true;
    }
    if (k == MAX_RATIONAL_SIZE) {
        size_t n = SIZE_MAX;
        if (!pl_has(v, "infinite", 0) && !pl_size_argument(p, v, &n))
            return false;
        p->ratio_room = n + 1;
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
    case THREADS:
        if (p->threading == PL_THREAD_HOST)
            return pl_atom_permission(p, "modify", "flag", flag);
        if (!on)
            for (const PlTask *t = p->tasks; t; t = t->next)
                if (pl_task_live(t)) {
                    pl_atom_permission(p, "modify", "flag", flag);
                    return pl_because(p, "Active threads");
                }
        p->threading = on ? PL_THREAD_ENABLED : PL_THREAD_DISABLED;
        if (!on)
            pl_stop_collector(p);
        break;
    case GC_THREAD:
        p->gc_thread = on;
        if (!on)
            pl_stop_collector(p);
        break;
    case PROTECT_STATIC_CODE:
        if (!on && p->protect_static_code)
            return pl_atom_permission(p, "set", "prolog_flag", flag);
        p->protect_static_code = on;
        break;
    case CHAR_CONVERSION: p->conversion = on; break;
    case DEBUG:
        pl_debug_mode(p->run.profiled ? &p->run.debugged : &p->debug, &p->trace, on);
        if (!on)
            *(p->run.profiled ? &p->run.traced : &p->run.tracing) = false;
        break;
    case UNKNOWN:
        if (module && module == p->system && strcmp(name, "error"))
            return pl_atom_permission(p, "modify", "flag", flag);
        pl_set_unknown_flag(p, module, name);
        break;
    case DOUBLE_QUOTES: pl_module_syntax(p, module)->double_quotes = name; break;
    case BACK_QUOTES: pl_module_syntax(p, module)->back_quotes = name; break;
    case VAR_TAG: pl_module_syntax(p, module)->var_tag = name; break;
    case OPTIMISE: p->text_flags.optimise = on; break;
    case DEBUG_INFO: p->text_flags.no_debug_info = !on; break;
    case XREF: p->text_flags.xref = on; break;
    case SANDBOXED_LOAD: p->text_flags.sandboxed = on; break;
    case AUTOLOAD:
        for (uint8_t i = 0; i < sizeof(autoload_values) / sizeof(*autoload_values); i++)
            if (autoload_values[i] && !strcmp(autoload_values[i], name))
                p->autoloads = i;
        break;
    case ISO: p->iso = on; break;
    case PREFER_RATIONALS: p->prefer_rationals = on; break;
    case ROUNDING: p->rounding = pl_rounding_mode(name); break;
    case RATIONAL_SYNTAX: pl_module_syntax(p, module)->natural_rationals = pl_has(v, "natural", 0); break;
    case ESCAPES: pl_module_syntax(p, module)->no_escapes = !on; break;
    case UNICODE_ESCAPES: p->short_escapes = !on; break;
    case UNICODE_ATOMS:
        if (!pl_unicode_policy(p, name))
            return false;
        p->unicode_atoms = name;
        break;
    case NORMALIZE_HOOK: p->normalize_hook = on; break;
    case QUASI_QUOTATIONS: p->no_quasi_quotations = !on; break;
    case DOTTED_ATOMS: p->dotted_atoms = on; break;
    case VARIABLE_FUNCTORS: p->variable_functors = on; break;
    case WRITE_ATTRIBUTES: p->write_attributes = pl_has(v, "ignore", 0) ? NULL : name; break;
    case UNKNOWN_OPTION: p->unknown_option = name; break;
    case INCOMPARABLE: p->needs_order = pl_has(v, "error", 0); break;
    case LARGE_RATIONAL: p->large_ratios_float = pl_has(v, "float", 0); break;
    case AMBIGUOUS_PAIR: p->pairs_refused = pl_has(v, "true", 0); break;
    case TOPLEVEL_THREAD: p->prompts_here = pl_has(v, "true", 0); break;
    case DEBUG_ON_INTERRUPT: pl_debug_interrupt(p, pl_has(v, "true", 0)); break;
    case TABLE_MONOTONIC: on = pl_has(v, "lazy", 0); /* fallthrough */
    case TABLE_INCREMENTAL:
    case TABLE_SHARED:
    case TABLE_SUBSUMPTIVE:
        p->table_defaults &= ~table_defaults[k];
        if (on)
            p->table_defaults |= table_defaults[k];
        break;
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
static bool assign_flag(Pl *p, const PlCall *call, FlagWrite how) {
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
    if (k < ENGINE_FLAGS) {
        if (!set_option(p, k, module, flag, x, how))
            return false;
        /* Whatever is loaded into the module user counts on the error. */
        return k != UNKNOWN || !pl_swi(p) || module || !strcmp(pl_unknown_flag(p, NULL), "error") ||
               pl_replace_call(p, call, pl_term(p, "print_message", pl_symbol_atom(p, "warning"),
                                                pl_symbol_atom(p, "unknown_in_module_user")));
    }
    if (!pl_swi(p))
        return pl_atom_domain(p, "prolog_flag", flag);
    PlCall normalized;
    Atom *args[2];
    if (!strncmp(name, "max_", 4)) {
        x = restraint_value(p, name, x);
        if (!x)
            return false;
        if (pl_has(x, "infinite", 0)) {
            for (struct PlFlag *f; (f = program_flag(p, name));)
                drop_flag(p, f);
            return true;
        }
        args[0] = call->args[0];
        args[1] = x;
        normalized = *call;
        normalized.args = args;
        call = &normalized;
    }
    struct PlFlag *f = program_flag(p, name);
    if (f)
        return set_flag(p, call, f, flag, how);
    Atom *value = pl_ordered_image(p, x);
    if (atom_has_vars(value))
        return pl_instantiation(p);
    FlagType type = type_of(p, value);
    struct PlFlag created = {.name = name, .type = type, .value = converted(p, type, value)};
    save_flag(p, created, how == PUSH ? LOCAL : DECLARE);
    return true;
}
bool pl_set_flag(Pl *p, const PlCall *call) {
    return assign_flag(p, call, UPDATE);
}
bool pl_push_flag(Pl *p, const PlCall *call) {
    return assign_flag(p, call, PUSH);
}
/* There is no largest and no smallest integer. The flags for them exist and have no value (13211-1, 7.11.1). */
static bool without_value(unsigned k) {
    return k == MAX_INTEGER || k == MIN_INTEGER;
}
static bool has_flag(const Pl *p, unsigned k) {
    return k < (pl_swi(p) ? ENGINE_FLAGS : BACK_QUOTES) && !without_value(k) &&
           (k != SYSTEM_THREAD_ID || pl_system_thread_id()) &&
           (k != MAX_INTEGER_SIZE || p->max_integer_size) &&
           (k != MAX_RATIONAL_SIZE || p->ratio_room);
}
/* Whether FLAG IS what VALUE says, which is not a variable. */
static bool says(Pl *p, Atom *value, const Atom *is) {
    int truth = pl_truth(pl_scan_resolve(p, value));
    return truth < 0 ? pl_atom_type(p, "bool", value) : truth == pl_truth(is);
}
static bool truth_flag(unsigned k) {
    return engine_flags[k].values == truth_values && k != XREF;
}
/* A value such as 'false' can be a member of an atom-valued flag.
 * The declaration determines the type independently of the current value. */
static Atom *flag_type_term(Pl *p, unsigned k, const struct PlFlag *f) {
    if (f)
        return type_term(p, f->type, f->choices);
    if (k == MAX_INTEGER_SIZE || k == MAX_RATIONAL_SIZE || k == SYSTEM_THREAD_ID ||
        k == STACK_LIMIT || k == AGC_MARGIN || k == HEARTBEAT)
        return type_term(p, INTEGRAL, NULL);
    bool boolean = k == BOUNDED || engine_flags[k].values == truth_values;
    return type_term(p, boolean ? BOOLEAN : ATOM, NULL);
}
static Atom *flag_access(Pl *p, unsigned k, const struct PlFlag *f) {
    bool fixed = f ? f->fixed : !*engine_flags[k].values ||
                               (k == THREADS && p->threading == PL_THREAD_HOST);
    return pl_symbol_atom(p, fixed ? "read" : "write");
}
static void flag_answer(Pl *p, const PlCall *call, PlAnswers *found, unsigned k,
                        const struct PlFlag *f, Atom *value) {
    Atom *row[5] = {pl_symbol_atom(p, f ? f->name : engine_flags[k].name), value};
    if (call->signature->arity == 5) {
        bool local = f ? f->shares != 0 : (p->private_settings & (UINT64_C(1) << k)) != 0;
        row[2] = pl_symbol_atom(p, local ? "local" : "global");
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
                return !without_value(k) && pl_atom_domain(p, "prolog_flag", flag);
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
    if (pl_swi(p)) {
        struct PlFlag *sets[] = {p->local_flags, program_flags(p)};
        for (size_t i = 0; i < 2; ++i)
            for (struct PlFlag *f = sets[i]; f; f = f->next) {
                if (i && named_flag(p->local_flags, f->name))
                    continue;
                bool same = f->truth && truth >= 0 && truth == pl_truth(f->value);
                flag_answer(p, &behind, &found, ENGINE_FLAGS, f, same ? NULL : pl_own_image(p, f->value));
            }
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
        return pl_defined_in(p, pred) ||
               (pl_swi(p) && (pl_reserved(p, all.name, arity) ||
                              pl_library_builtin(p, all.name, arity))) ||
               (entry && pl_effective_pred(entry)->promised);
    }
    if (module)
        PUSH_TEMP(all.modules.items, all.modules.count, all.modules.room, from);
    else
        pl_modules_in_view(p, from, &all.modules);
    for (Pred *pred = p->predicates.first; pred; pred = pred->later)
        if (pl_defined_in(p, pl_effective_pred(pred)) && (all.any || pl_among(&all.modules, pred->module)))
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
            !pl_given_character(p, call->args[i], &given[i])) {
            /* There a number that is no code is the picture of no character. */
            if (pl_swi(p) && i && pl_is_int64(pl_value(p, call->args[i])))
                p->error = NULL;
            return false;
        }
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
