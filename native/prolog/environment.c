#include "internal.h"

static const Name flags[] = {
    "bounded",      "max_integer",     "min_integer", "integer_rounding_function",
    "max_arity",    "char_conversion", "debug",       "unknown",
    "double_quotes"};
static Term *flag_value(Pl *p, unsigned k) {
    switch (k) {
    case 0: return atom(p, "true");
    case 1: return integer(p, INT64_MAX);
    case 2: return integer(p, INT64_MIN);
    case 3: return atom(p, "toward_zero");
    case 4: return integer(p, PL_MAX_ARITY);
    case 5: return atom(p, p->conversion ? "on" : "off");
    case 6: return atom(p, p->debug);
    case 7: return atom(p, p->unknown);
    default: return atom(p, p->double_quotes);
    }
}
static bool flag(Pl *p, Goal *g, Term *x, Term *v, bool set) {
    if (pl_tag(x) != VARIABLE && !is_atom(x))
        return pl_type(p, "atom", x);
    if (set && (pl_tag(x) == VARIABLE || pl_tag(v) == VARIABLE))
        return pl_instantiation(p);
    size_t n = sizeof(flags) / sizeof(*flags);
    if (pl_tag(x) == VARIABLE) {
        Rows rows = {0};
        for (size_t i = 0; i < n; i++)
            pl_add_row(p, &rows, atom(p, flags[i]), flag_value(p, i), NULL);
        return pl_rows(p, g, rows);
    }
    for (size_t i = 0; i < n; i++) {
        if (strcmp(pl_name(x), flags[i]))
            continue;
        if (!set)
            return unify(p, v, flag_value(p, i));
        if (i < 5)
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
    return pl_domain(p, "prolog_flag", x);
}
static bool current_predicate(Pl *p, Goal *g, Term *indicator) {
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
            Pred *pred = pl_pred(p, pl_name(name), pl_i64(arity), false);
            return pred && pred->defined;
        }
    }
    Rows rows = {0};
    for (size_t i = 0; i < PL_PRED_BUCKETS; i++)
        for (Pred *pred = p->preds[i]; pred; pred = pred->next) {
            if (!pred->defined)
                continue;
            if (pl_tag(indicator) != VARIABLE) {
                Term *name = arg(indicator, 0), *arity = arg(indicator, 1);
                if ((is_atom(name) && pl_name(name) != pred->name) ||
                    (pl_tag(arity) == INTEGER && pl_i64(arity) != pred->arity))
                    continue;
            }
            pl_add_row(p, &rows, pl_indicator(p, pred->name, pred->arity), NULL, NULL);
        }
    return pl_rows(p, g, rows);
}
static bool current_op(Pl *p, Goal *g, Term *priority, Term *spec, Term *name) {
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
    Rows rows = {0};
    for (Operator *op = p->ops; op; op = op->next) {
        if (!op->priority || (is_atom(name) && op->name != pl_name(name)) ||
            (is_atom(spec) && op->spec != pl_name(spec)) ||
            (pl_tag(priority) == INTEGER && op->priority != pl_i64(priority)))
            continue;
        pl_add_row(p, &rows, integer(p, op->priority), atom(p, op->spec), atom(p, op->name));
    }
    return pl_rows(p, g, rows);
}
static bool convert_char(Pl *p, Goal *g, Term *x, Term *y, bool set) {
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
    Rows rows = {0};
    for (Conversion *row = p->conversions; row; row = row->next) {
        if (row->from == row->to || (a >= 0 && row->from != a) || (b >= 0 && row->to != b))
            continue;
        char s[5], t[5];
        pl_utf8(s, row->from);
        pl_utf8(t, row->to);
        pl_add_row(p, &rows, atom(p, s), atom(p, t), NULL);
    }
    return pl_rows(p, g, rows);
}
bool pl_environment(Pl *p, Goal *g, bool *found) {
    Term *call = deref(g->term);
    Term *x = pl_arity(call) ? arg(call, 0) : NULL, *y = pl_arity(call) >= 2 ? arg(call, 1) : NULL;
    *found = true;
    if (has(call, "current_prolog_flag", 2))
        return flag(p, g, x, y, false);
    if (has(call, "set_prolog_flag", 2))
        return flag(p, g, x, y, true);
    if (has(call, "current_predicate", 1))
        return current_predicate(p, g, x);
    if (has(call, "current_op", 3))
        return current_op(p, g, x, y, arg(call, 2));
    if (has(call, "char_conversion", 2))
        return convert_char(p, g, x, y, true);
    if (has(call, "current_char_conversion", 2))
        return convert_char(p, g, x, y, false);
    *found = false;
    return false;
}
