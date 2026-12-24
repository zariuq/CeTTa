#include <float.h>
#include <limits.h>
#include <unistd.h>
#include "internal.h"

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
    [AUTOLOAD] = {"autoload", truth_values},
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
};
/* The other flags of the SWI profile are a program's own. A flag has the
 * type of its first value unless it is declared with another. */
typedef enum { ANY, BOOLEAN, ATOM, INTEGRAL, FLOATING } FlagType;
struct PlFlag {
    struct PlFlag *next;
    Name name;
    FlagType type;
    bool fixed;
    Term *choices; /* the values of the type oneof(List) */
    Term *value;
    Arena store;
};
static const struct {
    Name name, value;
    bool fixed;
} initial_flags[] = {
    {"access_level", "user."},
    {"address_bits", "64.", true},
    {"color_term", "true."},
    {"determinism_error", "error."},
    {"emulated_dialect", "swi.", true},
    {"float_max", "1.7976931348623157e308.", true},
    {"float_min", "2.2250738585072014e-308.", true},
    {"float_max_integer", "9007199254740992.0.", true},
    {"float_min_integer", "-9007199254740992.0.", true},
    {"generate_debug_info", "true."},
    {"max_char_code", "0x10ffff.", true},
    {"max_tagged_integer", "0x7fffffffffffffff.", true},
    {"message_context", "[thread]."},
    {"min_tagged_integer", "-0x8000000000000000.", true},
    {"occurs_check", "false.", true},
#if defined(__linux__)
    {"linux", "true.", true},
#elif defined(__APPLE__)
    {"apple", "true.", true},
#endif
    {"on_error", "print."},
    {"on_warning", "print."},
    {"path_sep", "(:).", true},
    {"protect_static_code", "false.", true},
    {"rationals", "true.", true},
    {"report_error", "true."},
    {"threads", "false.", true},
    {"tty_control", "false."},
    {"unix", "true.", true},
    {"user_flags", "silent.", true},
    {"verbose", "silent."},
    {"verbose_load", "silent."},
    {"version", "100121.", true},
    {"version_data", "swi(10,1,21,[]).", true},
    {"xref", "false."},
};
static int truth(Term *v) {
    if (has(v, "true", 0) || has(v, "on", 0))
        return 1;
    return has(v, "false", 0) || has(v, "off", 0) ? 0 : -1;
}
static Term *truth_value(Pl *p, bool value) {
    if (pl_swi(p))
        return atom(p, value ? "true" : "false");
    return atom(p, value ? "on" : "off");
}
static void store_flag(Pl *p, struct PlFlag *f, Term *value) {
    Arena old = f->store;
    arena_init(&f->store);
    f->value = pl_copy(p, &f->store, value, false);
    arena_free(&old);
}
static struct PlFlag *new_flag(Pl *p, Name name, Term *value) {
    struct PlFlag *f = pl_alloc(&p->db, sizeof(*f));
    *f = (struct PlFlag){.next = p->flags_of_program, .name = name};
    f->type = truth(value) >= 0           ? BOOLEAN
              : is_atom(value)            ? ATOM
              : pl_tag(value) == INTEGER ||
                      pl_tag(value) == PL_BIGINT
                  ? INTEGRAL
              : pl_tag(value) == REAL ? FLOATING
                                      : ANY;
    arena_init(&f->store);
    p->flags_of_program = f;
    store_flag(p, f, value);
    return f;
}
static struct PlFlag *program_flags(Pl *p) {
    if (p->flags_of_program)
        return p->flags_of_program;
    for (size_t i = 0; i < sizeof(initial_flags) / sizeof(*initial_flags); i++) {
        Input in = {.text = initial_flags[i].value, .line = 1};
        Term *value = pl_read(p, &in, &(Vars){0});
        if (!value)
            pl_exhausted();
        new_flag(p, intern(p, initial_flags[i].name), value)->fixed = initial_flags[i].fixed;
    }
    Term *args = nil(p);
    for (int i = p->argc; i; --i)
        args = cons(p, atom(p, p->argv[i - 1]), args);
    new_flag(p, intern(p, "argv"), args);
    const char *directory = getenv("TMPDIR");
    new_flag(p, intern(p, "tmp_dir"), atom(p, directory && *directory ? directory : "/tmp"));
    new_flag(p, intern(p, "pid"), integer(p, getpid()))->fixed = true;
    new_flag(p, intern(p, "cpu_count"), integer(p, sysconf(_SC_NPROCESSORS_ONLN)));
    return p->flags_of_program;
}
void pl_free_flags(Pl *p) {
    for (struct PlFlag *f = p->flags_of_program; f; f = f->next)
        arena_free(&f->store);
}
static struct PlFlag *program_flag(Pl *p, Name name);
/* What the program's flag NAME is, if that is an atom. */
Name pl_flag_atom(Pl *p, const char *name) {
    struct PlFlag *f = program_flag(p, intern(p, name));
    return f && is_atom(f->value) ? pl_name(f->value) : NULL;
}
static struct PlFlag *program_flag(Pl *p, Name name) {
    struct PlFlag *f = program_flags(p);
    while (f && f->name != name)
        f = f->next;
    return f;
}
/* The flag cpu_count, or 0 while the program has not used its flags. */
unsigned pl_workers(Pl *p) {
    struct PlFlag *f = p->flags_of_program ? program_flag(p, intern(p, "cpu_count")) : NULL;
    int64_t n = f && pl_tag(f->value) == INTEGER ? pl_i64(f->value) : 0;
    return n < 1 ? 0 : n > 1024 ? 1024 : (unsigned)n;
}
Name pl_temporary_directory(Pl *p) {
    struct PlFlag *f = program_flag(p, intern(p, "tmp_dir"));
    return f && is_atom(f->value) ? pl_name(f->value) : "/tmp";
}
/* The value as the flag stores it. An integer can initialize a float. */
static Term *typed(Pl *p, const struct PlFlag *f, FlagType type, Term *v) {
    static const Name names[] = {
        [BOOLEAN] = "bool", [ATOM] = "atom", [INTEGRAL] = "integer", [FLOATING] = "float"};
    bool integral = pl_tag(v) == INTEGER || pl_tag(v) == PL_BIGINT;
    if (type == BOOLEAN && truth(v) >= 0)
        return truth_value(p, truth(v));
    if (type == FLOATING && pl_tag(v) == INTEGER)
        return real(p, (double)pl_i64(v));
    if (type == ANY || (type == ATOM && is_atom(v)) || (type == INTEGRAL && integral) ||
        (type == FLOATING && pl_tag(v) == REAL)) {
        for (Term *c = f ? f->choices : NULL; c; c = arg(c, 1)) {
            if (pl_is_nil(p, c)) {
                pl_fault(p, binary(p, "domain_error", unary(p, "oneof", f->choices), v));
                return NULL;
            }
            if (!pl_compare(p, arg(c, 0), v))
                break;
        }
        return v;
    }
    pl_type(p, names[type], v);
    return NULL;
}
static bool closed(Pl *p, Term *t) {
    size_t n;
    pl_drop(pl_vars(p, t, &n));
    return !n;
}
static bool create_flag(Pl *p, Term *name, Term *value, Term *options) {
    if (pl_tag(name) == VARIABLE || !closed(p, value))
        return pl_instantiation(p);
    if (!is_atom(name))
        return pl_type(p, "atom", name);
    struct PlFlag *f = program_flag(p, pl_name(name));
    bool fixed = false, keep = false, typed_flag = false;
    FlagType type = ANY;
    Term *choices = NULL;
    for (; pl_is_cell(p, options); options = arg(options, 1)) {
        Term *option = arg(options, 0), *x = pl_arity(option) == 1 ? arg(option, 0) : NULL;
        if (has(option, "access", 1)) {
            if (!has(x, "read_only", 0) && !has(x, "read_write", 0))
                return pl_domain(p, "prolog_flag_access", x);
            fixed = has(x, "read_only", 0);
        } else if (has(option, "keep", 1)) {
            if (truth(x) < 0)
                return pl_type(p, "bool", x);
            keep = truth(x);
        } else if (has(option, "type", 1)) {
            typed_flag = true;
            choices = has(x, "oneof", 1) ? arg(x, 0) : NULL;
            type = choices || has(x, "atom", 0) ? ATOM
                   : has(x, "boolean", 0)       ? BOOLEAN
                   : has(x, "integer", 0)       ? INTEGRAL
                                                : FLOATING;
            if (has(x, "term", 0))
                type = ANY;
            else if (type == FLOATING && !has(x, "float", 0))
                return pl_domain(p, "prolog_flag_type", x);
        }
    }
    if (pl_tag(options) == VARIABLE)
        return pl_instantiation(p);
    if (!pl_is_nil(p, options))
        return pl_type(p, "list", options);
    for (unsigned k = 0; k < ENGINE_FLAGS; k++)
        if (!strcmp(pl_name(name), engine_flags[k].name))
            return pl_permission(p, "modify", "flag", name);
    if (f && keep)
        return true;
    if (f && f->fixed)
        return pl_permission(p, "modify", "flag", name);
    struct PlFlag wanted = {.choices = choices};
    value = typed(p, typed_flag ? &wanted : f, typed_flag ? type : f ? f->type : ANY, value);
    if (!value)
        return false;
    if (f)
        store_flag(p, f, value);
    else
        f = new_flag(p, pl_name(name), value);
    if (typed_flag) {
        f->type = type;
        f->choices = choices ? pl_copy(p, &p->db, choices, false) : NULL;
    }
    f->fixed = fixed;
    return true;
}
static Term *engine_value(Pl *p, unsigned k) {
    switch (k) {
    case BOUNDED: return atom(p, pl_swi(p) ? "false" : "true");
    case MAX_INTEGER: return integer(p, INT64_MAX);
    case MIN_INTEGER: return integer(p, INT64_MIN);
    case ROUNDING_FUNCTION: return atom(p, "toward_zero");
    case MAX_ARITY: return integer(p, PL_MAX_ARITY);
    case CHAR_CONVERSION: return truth_value(p, p->conversion);
    case DEBUG: return truth_value(p, p->debug);
    case UNKNOWN: return atom(p, p->unknown);
    case DOUBLE_QUOTES: return atom(p, p->syntax.double_quotes);
    case BACK_QUOTES: return atom(p, p->syntax.back_quotes);
    case ENCODING: return atom(p, "utf8");
    case DIALECT: return atom(p, "swi");
    case OPTIMISE: return truth_value(p, p->optimise);
    case AUTOLOAD: return truth_value(p, p->autoload_enabled);
    case ISO: return truth_value(p, p->iso);
    case PREFER_RATIONALS: return truth_value(p, p->prefer_rationals);
    case ROUNDING: return atom(p, pl_rounding_name(p->rounding));
    case RATIONAL_SYNTAX: return atom(p, p->syntax.natural_rationals ? "natural" : "compatibility");
    case ESCAPES: return truth_value(p, !p->syntax.no_escapes);
    case UNICODE_ESCAPES: return truth_value(p, !p->short_escapes);
    case VAR_PREFIX: return truth_value(p, p->syntax.var_prefix);
    case TYPE_CHECK: return atom(p, p->type_check);
    }
    bool special = p->special_floats & 1u << (k - OVERFLOW);
    if (k == UNDERFLOW_)
        return atom(p, special ? "error" : "ignore");
    return atom(p, !special ? "error" : k == UNDEFINED ? "nan" : "infinity");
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
static bool set_engine_flag(Pl *p, unsigned k, Term *flag, Term *v) {
    const char *values = engine_flags[k].values;
    if (!*values)
        return pl_permission(p, "modify", "flag", flag);
    bool boolean = values == truth_values;
    if (pl_swi(p) && (boolean ? truth(v) < 0 : !is_atom(v)))
        return pl_type(p, boolean ? "bool" : "atom", v);
    bool ok = is_atom(v) && pl_one_of(values, pl_name(v));
    if (!pl_swi(p))
        ok = ok && !has(v, boolean ? "true" : "string", 0) && !has(v, "false", 0);
    if (!ok)
        return pl_domain(p, (k >= OVERFLOW && k <= ROUNDING) || !pl_swi(p) ? "flag_value" : engine_flags[k].name,
                         pl_swi(p) ? v : binary(p, "+", flag, v));
    bool on = truth(v) == 1;
    switch (k) {
    case CHAR_CONVERSION: p->conversion = on; break;
    case DEBUG: p->debug = on; break;
    case UNKNOWN: p->unknown = pl_name(v); break;
    case DOUBLE_QUOTES: p->syntax.double_quotes = pl_name(v); break;
    case BACK_QUOTES: p->syntax.back_quotes = pl_name(v); break;
    case OPTIMISE: p->optimise = on; break;
    case AUTOLOAD: p->autoload_enabled = on; break;
    case ISO: p->iso = on; break;
    case PREFER_RATIONALS: p->prefer_rationals = on; break;
    case ROUNDING: p->rounding = pl_rounding_mode(pl_name(v)); break;
    case RATIONAL_SYNTAX: p->syntax.natural_rationals = has(v, "natural", 0); break;
    case ESCAPES: p->syntax.no_escapes = !on; break;
    case UNICODE_ESCAPES: p->short_escapes = !on; break;
    case VAR_PREFIX: p->syntax.var_prefix = on; break;
    case TYPE_CHECK: p->type_check = pl_name(v); break;
    case OVERFLOW:
    case ZERO_DIV:
    case UNDEFINED:
    case UNDERFLOW_: {
        unsigned char bit = 1u << (k - OVERFLOW);
        p->special_floats &= ~bit;
        if (has(v, "error", 0) == (k == UNDERFLOW_))
            p->special_floats |= bit;
    }
    }
    return true;
}
static bool set_flag(Pl *p, Term *flag, Term *value) {
    if (pl_tag(flag) == VARIABLE || pl_tag(value) == VARIABLE)
        return pl_instantiation(p);
    if (!is_atom(flag))
        return pl_type(p, "atom", flag);
    for (unsigned k = 0; k < (pl_swi(p) ? ENGINE_FLAGS : BACK_QUOTES); k++)
        if (!strcmp(pl_name(flag), engine_flags[k].name))
            return set_engine_flag(p, k, flag, value);
    if (!pl_swi(p))
        return pl_domain(p, "prolog_flag", flag);
    if (!closed(p, value))
        return pl_instantiation(p);
    struct PlFlag *f = program_flag(p, pl_name(flag));
    if (f && f->fixed)
        return pl_permission(p, "modify", "flag", flag);
    if (!f)
        new_flag(p, pl_name(flag), value);
    else if (!(value = typed(p, f, f->type, value)))
        return false;
    else
        store_flag(p, f, value);
    return true;
}
static bool current_flag(Pl *p, Term *flag, Term *value, Rows *rows) {
    Name name = is_atom(flag) ? pl_name(flag) : NULL;
    if (!name && pl_tag(flag) != VARIABLE)
        return pl_type(p, "atom", flag);
    for (unsigned k = 0; k < (pl_swi(p) ? ENGINE_FLAGS : BACK_QUOTES); k++) {
        /* SWI has no largest and smallest integer. */
        if ((name && strcmp(name, engine_flags[k].name)) ||
            (pl_swi(p) && (k == MAX_INTEGER || k == MIN_INTEGER)))
            continue;
        if (name && pl_swi(p) && engine_flags[k].values == truth_values &&
            pl_tag(value) != VARIABLE && truth(value) < 0)
            return pl_type(p, "bool", value);
        pl_add_row(p, rows, atom(p, engine_flags[k].name), engine_value(p, k), NULL);
    }
    if (!pl_swi(p))
        return rows->first != NULL || pl_domain(p, "prolog_flag", flag);
    if (!name || !rows->first)
        for (struct PlFlag *f = program_flags(p); f; f = f->next)
            if (!name || name == f->name)
                pl_add_row(p, rows, atom(p, f->name), pl_copy(p, p->heap, f->value, false), NULL);
    return rows->first != NULL;
}
static bool current_predicate(Pl *p, Term **query, Rows *rows) {
    Name module = NULL;
    Term *indicator = arg(*query, 0);
    Term *given = indicator;
    bool anywhere = false;
    for (; pl_swi(p) && has(indicator, ":", 2); indicator = arg(indicator, 1)) {
        Term *m = arg(indicator, 0);
        anywhere = pl_tag(m) == VARIABLE;
        if (!anywhere && !is_atom(m))
            return pl_type(p, "atom", m);
        module = anywhere || has(m, "user", 0) ? NULL : pl_name(m);
    }
    if (pl_swi(p) && has(indicator, "//", 2) && pl_tag(arg(indicator, 1)) == INTEGER)
        /* A grammar rule has two more arguments. */
        indicator = binary(p, "/", arg(indicator, 0), integer(p, pl_i64(arg(indicator, 1)) + 2));
    if (pl_tag(indicator) != VARIABLE) {
        if (!has(indicator, "/", 2))
            return pl_type(p, "predicate_indicator", indicator);
        Term *name = arg(indicator, 0), *arity = arg(indicator, 1);
        if ((pl_tag(name) != VARIABLE && !is_atom(name)) ||
            (pl_tag(arity) != VARIABLE && (pl_tag(arity) != INTEGER || pl_i64(arity) < 0)))
            return pl_type(p, "predicate_indicator", indicator);
        if (is_atom(name) && pl_tag(arity) == INTEGER && pl_i64(arity) > PL_MAX_ARITY)
            return false;
        if (is_atom(name) && pl_tag(arity) == INTEGER && !anywhere) {
            Pred *pred = pl_lookup_procedure(p, module, pl_name(name), pl_i64(arity));
            return (pred && pred->defined) ||
                   (pl_swi(p) && (pl_reserved(p, pl_name(name), pl_i64(arity)) ||
                                  pl_library_builtin(p, pl_name(name), pl_i64(arity)))) ||
                   (p->autoload &&
                    pl_auto_declared(p, module, pl_name(name), (unsigned)pl_i64(arity)));
        }
    }
    for (size_t i = 0; i < PL_PRED_BUCKETS; i++)
        for (Pred *pred = p->preds[i]; pred; pred = pred->next) {
            if (!pred->defined || (pred->module != module && !anywhere))
                continue;
            if (pl_tag(indicator) != VARIABLE) {
                Term *name = arg(indicator, 0), *arity = arg(indicator, 1);
                if ((is_atom(name) && pl_name(name) != pred->name) ||
                    (pl_tag(arity) == INTEGER && pl_i64(arity) != pred->arity))
                    continue;
            }
            Term *found = pl_indicator(p, pred->name, pred->arity);
            if (anywhere)
                found = binary(p, ":", atom(p, pred->module ? pred->module : "user"), found);
            pl_add_row(p, rows, found, NULL, NULL);
        }
    if (pl_swi(p) && !anywhere && (!module || !strcmp(module, "system"))) {
        pl_builtin_rows(p, rows, indicator);
        pl_library_builtin_rows(p, rows, indicator);
    }
    if (anywhere && pl_tag(indicator) != VARIABLE && is_atom(arg(indicator, 0)) &&
             pl_tag(arg(indicator, 1)) == INTEGER &&
             pl_reserved(p, pl_name(arg(indicator, 0)), pl_i64(arg(indicator, 1))))
        pl_add_row(p, rows, binary(p, ":", atom(p, "system"), indicator), NULL, NULL);
    if (anywhere)
        while (pl_tag(arg(given, 0)) != VARIABLE)
            given = arg(given, 1);
    else
        given = indicator;
    *query = unary(p, "current_predicate", given);
    return rows->first != NULL;
}
static bool current_op(Pl *p, Term **query, Rows *rows) {
    Term *priority = arg(*query, 0), *spec = arg(*query, 1), *name = arg(*query, 2);
    if (!p->strict && pl_tag(priority) != VARIABLE && pl_tag(priority) != INTEGER)
        return pl_type(p, "integer", priority);
    if (pl_tag(priority) != VARIABLE &&
        (pl_tag(priority) != INTEGER || pl_i64(priority) < (p->strict ? 1 : 0) ||
         pl_i64(priority) > 1200))
        return pl_domain(p, "operator_priority", priority);
    if (!p->strict && pl_tag(spec) != VARIABLE && !is_atom(spec))
        return pl_type(p, "atom", spec);
    if (pl_tag(spec) != VARIABLE && (!is_atom(spec) || !pl_spec(pl_name(spec))))
        return pl_domain(p, "operator_specifier", spec);
    name = pl_without_modules(p, name);
    if (pl_tag(name) != VARIABLE && !is_atom(name))
        return pl_type(p, "atom", name);
    *query = functor(p, "current_op", 3);
    *pl_arg_slot(*query, 0) = priority;
    *pl_arg_slot(*query, 1) = spec;
    *pl_arg_slot(*query, 2) = name;
    for (Operator *op = p->ops; op; op = op->next) {
        if (!op->priority || (is_atom(name) && op->name != pl_name(name)) ||
            (is_atom(spec) && op->spec != pl_name(spec)) ||
            (pl_tag(priority) == INTEGER && op->priority != pl_i64(priority)))
            continue;
        pl_add_row(p, rows, integer(p, op->priority), atom(p, op->spec), atom(p, op->name));
    }
    return rows->first != NULL;
}
static bool convert_char(Pl *p, Term *x, Term *y, Rows *rows) {
    bool set = !rows;
    int a = -1, b = -1;
    if (set || pl_tag(x) != VARIABLE) {
        a = pl_character(p, x, false);
        if (a < 0)
            return false;
    }
    if (set || pl_tag(y) != VARIABLE) {
        b = pl_character(p, y, false);
        if (b < 0)
            return false;
    }
    if (set) {
        Conversion **slot = &p->conversions;
        while (*slot && (*slot)->from != a)
            slot = &(*slot)->next;
        if (!*slot) {
            if (a == b)
                return true;
            *slot = pl_alloc(&p->db, sizeof(**slot));
            (*slot)->from = a;
        }
        (*slot)->to = b;
        return true;
    }
    for (Conversion *row = p->conversions; row; row = row->next) {
        if (row->from == row->to || (a >= 0 && row->from != a) || (b >= 0 && row->to != b))
            continue;
        char s[5], t[5];
        pl_utf8(s, row->from);
        pl_utf8(t, row->to);
        pl_add_row(p, rows, atom(p, s), atom(p, t), NULL);
    }
    return rows->first != NULL;
}

PlEnvironmentQuery pl_environment_query(Name name, unsigned arity) {
    if (*name != 'c')
        return PL_INSPECT_NONE;
    if (arity == 1 && !strcmp(name, "current_predicate"))
        return PL_INSPECT_PREDICATES;
    if (arity == 3 && !strcmp(name, "current_op"))
        return PL_INSPECT_OPERATORS;
    if (arity == 2 && !strcmp(name, "current_prolog_flag"))
        return PL_INSPECT_FLAGS;
    if (arity == 2 && !strcmp(name, "current_char_conversion"))
        return PL_INSPECT_CONVERSIONS;
    return PL_INSPECT_NONE;
}

/* Collect closed rows at entry. A known predicate indicator is a
 * membership test and can succeed without supplying any bindings. */
bool pl_environment_rows(Pl *p, PlEnvironmentQuery what, Term **query, Rows *rows) {
    Term *call = *query;
    switch (what) {
    case PL_INSPECT_PREDICATES: return current_predicate(p, query, rows);
    case PL_INSPECT_OPERATORS: return current_op(p, query, rows);
    case PL_INSPECT_FLAGS: return current_flag(p, arg(call, 0), arg(call, 1), rows);
    case PL_INSPECT_CONVERSIONS: return convert_char(p, arg(call, 0), arg(call, 1), rows);
    case PL_INSPECT_NONE: break;
    }
    abort();
}

bool pl_environment(Pl *p, Term *call, bool *found) {
    *found = true;
    if (has(call, "set_prolog_flag", 2))
        return set_flag(p, arg(call, 0), arg(call, 1));
    if (pl_swi(p) && has(call, "create_prolog_flag", 3))
        return create_flag(p, arg(call, 0), arg(call, 1), arg(call, 2));
    if (has(call, "char_conversion", 2))
        return convert_char(p, arg(call, 0), arg(call, 1), NULL);
    *found = false;
    return false;
}
