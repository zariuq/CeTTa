#include "internal.h"

static const Name flags[] = {
    "bounded",       "max_integer",     "min_integer", "integer_rounding_function",
    "max_arity",     "char_conversion", "debug",       "unknown",
    "double_quotes", "encoding",        "dialect",     "argv",
    "optimise",      "autoload"};
static Term *flag_value(Pl *p, unsigned k) {
    switch (k) {
    case 0: return atom(p, pl_swi(p) ? "false" : "true");
    case 1: return integer(p, INT64_MAX);
    case 2: return integer(p, INT64_MIN);
    case 3: return atom(p, "toward_zero");
    case 4: return integer(p, PL_MAX_ARITY);
    case 5: return atom(p, p->conversion ? "on" : "off");
    case 6: return atom(p, p->debug);
    case 7: return atom(p, p->unknown);
    case 9: return atom(p, "utf8");
    case 10: return atom(p, "swi");
    case 11: {
        Term *args = nil(p);
        for (int i = p->argc; i; --i)
            args = cons(p, atom(p, p->argv[i - 1]), args);
        return args;
    }
    case 12: return atom(p, p->optimise ? "true" : "false");
    case 13: return atom(p, p->autoload_enabled ? "true" : "false");
    default: return atom(p, p->double_quotes);
    }
}
static bool flag(Pl *p, Term *x, Term *v, Rows *rows) {
    bool set = !rows;
    if (pl_tag(x) != VARIABLE && !is_atom(x))
        return pl_type(p, "atom", x);
    if (set && (pl_tag(x) == VARIABLE || pl_tag(v) == VARIABLE))
        return pl_instantiation(p);
    size_t n = pl_swi(p) ? sizeof(flags) / sizeof(*flags) : 9;
    if (pl_tag(x) == VARIABLE) {
        for (size_t i = 0; i < n; i++)
            if (!pl_swi(p) || (i != 1 && i != 2))
                pl_add_row(p, rows, atom(p, flags[i]), flag_value(p, i), NULL);
        return rows->first != NULL;
    }
    for (size_t i = 0; i < n; i++) {
        if (strcmp(pl_name(x), flags[i]))
            continue;
        if (!set) {
            if (pl_swi(p) && (i == 1 || i == 2))
                return false;
            pl_add_row(p, rows, x, flag_value(p, i), NULL);
            return true;
        }
        if (i == 12 || i == 13) {
            if (!has(v, "true", 0) && !has(v, "false", 0))
                return pl_domain(p, "flag_value", binary(p, "+", x, v));
            if (i == 12)
                p->optimise = has(v, "true", 0);
            else
                p->autoload_enabled = has(v, "true", 0);
            return true;
        }
        if (i == 9)
            return has(v, "utf8", 0) || pl_domain(p, "flag_value", binary(p, "+", x, v));
        if (i < 5 || i >= 10)
            return pl_permission(p, "modify", "flag", x);
        if (i == 5 || i == 6) {
            if (has(v, "on", 0) || has(v, "off", 0)) {
                if (i == 5)
                    p->conversion = has(v, "on", 0);
                else
                    p->debug = pl_name(v);
                return true;
            }
        } else if (i == 7) {
            if (has(v, "error", 0) || has(v, "warning", 0) || has(v, "fail", 0)) {
                p->unknown = pl_name(v);
                return true;
            }
        } else if (has(v, "atom", 0) || has(v, "codes", 0) || has(v, "chars", 0) ||
                   (p->extension && has(v, "string", 0))) {
            p->double_quotes = pl_name(v);
            return true;
        }
        return pl_domain(p, "flag_value", binary(p, "+", x, v));
    }
    return (set || !pl_swi(p)) && pl_domain(p, "prolog_flag", x);
}
static bool current_predicate(Pl *p, Term **query, Rows *rows) {
    Name module = NULL;
    Term *indicator = arg(*query, 0);
    Term *given = indicator;
    if (pl_swi(p) && !(indicator = pl_strip_module(p, indicator, &module)))
        return false;
    if (pl_tag(indicator) != VARIABLE) {
        if (!has(indicator, "/", 2))
            return pl_type(p, "predicate_indicator", indicator);
        Term *name = arg(indicator, 0), *arity = arg(indicator, 1);
        if ((pl_tag(name) != VARIABLE && !is_atom(name)) ||
            (pl_tag(arity) != VARIABLE && (pl_tag(arity) != INTEGER || pl_i64(arity) < 0)))
            return pl_type(p, "predicate_indicator", indicator);
        if (is_atom(name) && pl_tag(arity) == INTEGER) {
            if (pl_i64(arity) > PL_MAX_ARITY)
                return false;
            Pred *pred = pl_lookup_procedure(p, module, pl_name(name), pl_i64(arity));
            return (pred && pred->defined) ||
                   (pl_swi(p) && pl_reserved(p, pl_name(name), pl_i64(arity))) ||
                   (p->autoload &&
                    pl_auto_declared(p, module, pl_name(name), (unsigned)pl_i64(arity)));
        }
    }
    for (size_t i = 0; i < PL_PRED_BUCKETS; i++)
        for (Pred *pred = p->preds[i]; pred; pred = pred->next) {
            if (!pred->defined || pred->module != module)
                continue;
            if (pl_tag(indicator) != VARIABLE) {
                Term *name = arg(indicator, 0), *arity = arg(indicator, 1);
                if ((is_atom(name) && pl_name(name) != pred->name) ||
                    (pl_tag(arity) == INTEGER && pl_i64(arity) != pred->arity))
                    continue;
            }
            pl_add_row(p, rows, pl_indicator(p, pred->name, pred->arity), NULL, NULL);
        }
    if (pl_swi(p))
        pl_builtin_rows(p, rows, indicator);
    if (given != indicator)
        *query = unary(p, "current_predicate", indicator);
    return rows->first != NULL;
}
static bool current_op(Pl *p, Rows *rows, Term *priority, Term *spec, Term *name) {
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
    if (pl_tag(name) != VARIABLE && !is_atom(name))
        return pl_type(p, "atom", name);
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
    case PL_INSPECT_OPERATORS: return current_op(p, rows, arg(call, 0), arg(call, 1), arg(call, 2));
    case PL_INSPECT_FLAGS: return flag(p, arg(call, 0), arg(call, 1), rows);
    case PL_INSPECT_CONVERSIONS: return convert_char(p, arg(call, 0), arg(call, 1), rows);
    case PL_INSPECT_NONE: break;
    }
    abort();
}

bool pl_environment(Pl *p, Goal *g, bool *found) {
    Term *call = deref(g->term);
    *found = true;
    if (has(call, "set_prolog_flag", 2))
        return flag(p, arg(call, 0), arg(call, 1), NULL);
    if (has(call, "char_conversion", 2))
        return convert_char(p, arg(call, 0), arg(call, 1), NULL);
    PlEnvironmentQuery what = pl_environment_query(pl_name(call), pl_arity(call));
    if (what == PL_INSPECT_NONE) {
        *found = false;
        return false;
    }
    Rows rows = {0};
    Term *query = call;
    if (!pl_environment_rows(p, what, &query, &rows))
        return false;
    if (query != call)
        g = pl_goal(p, CALL, query, g->next, g->handler, g->cut);
    return !rows.first || pl_rows(p, g, rows);
}
