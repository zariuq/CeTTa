#include "streams.h"
#include "cells.h"

/* Terms are written to streams as cells. */
static Atom *captured(Pl *p, Term *x) {
    return x ? pl_capture_term(p, x, &p->scratch) : NULL;
}
static Stream *selected(Pl *p, Term *x, bool input, int binary) {
    return pl_select_stream(p, captured(p, x), input, binary);
}
/* Output can go to a term such as atom(A), which receives its text. */
static bool sink(Term *dest) {
    return has(dest, "string", 1) || has(dest, "atom", 1) || has(dest, "codes", 1) ||
           has(dest, "chars", 1) || has(dest, "codes", 2) || has(dest, "chars", 2);
}
static bool deliver(Pl *p, Term *dest, const char *bytes, size_t n) {
    if (has(dest, "string", 1) && !pl_result_fits(p, sizeof(Atom) + 1, n, 1))
        return false;
    /* At least one list cell per four UTF-8 bytes. */
    if (!has(dest, "string", 1) && !has(dest, "atom", 1) &&
        !pl_result_fits(p, 0, n / 4, sizeof(Atom) + 3 * sizeof(Atom *)))
        return false;
    Term *result = pl_owned_leaf(p, atom_string_n(p->heap, n ? bytes : "", n));
    if (!has(dest, "string", 1)) {
        Name text = pl_string_spelling(p, result);
        if (has(dest, "atom", 1))
            result = atom(p, text);
        else {
            result = pl_chars(p, text, !strcmp(pl_name(dest), "codes"));
            if (p->error)
                return false;
            if (pl_arity(dest) == 2) {
                Term **tail = &result;
                while (pl_is_cell(p, *tail))
                    tail = pl_arg_slot(*tail, 1);
                *tail = raw_arg(dest, 1);
            }
        }
    }
    return unify(p, arg(dest, 0), result);
}
static bool options(Pl *p, Term *list, Term ***items, size_t *n) {
    *n = 0;
    if (!list)
        return true;
    if (pl_swi(p) && pl_tag(list) == FUNCTOR && !strcmp(pl_name(list), PL_DICT)) {
        /* A dict has each value before its key. */
        *items = pl_raw(p->heap, (pl_arity(list) / 2 + 1) * sizeof(Term *));
        for (unsigned i = 1; i + 1 < pl_arity(list); i += 2) {
            if (!is_atom(arg(list, i + 1)))
                return pl_type(p, "atom", arg(list, i + 1));
            (*items)[(*n)++] = unary(p, pl_name(arg(list, i + 1)), arg(list, i));
        }
        return true;
    }
    if (pl_swi(p) && !pl_list_tail(list, NULL, true) && pl_acyclic(p, list)) {
        while (pl_is_cell(p, list))
            list = arg(list, 1);
        return pl_type(p, "list", list);
    }
    if (!pl_items(p, list, false, items, n))
        return false;
    for (size_t i = 0; i < *n; i++)
        if (pl_tag((*items)[i]) == VARIABLE)
            return pl_instantiation(p);
    return true;
}
/* SWI's options are Name(Value) or Name = Value, and Name for Name(true).
 * An operation ignores the names that it does not know. */
static Term *swi_option(Pl *p, Term *item, Name *name) {
    Term *value = NULL;
    if (has(item, "=", 2) && is_atom(arg(item, 0))) {
        value = arg(item, 1);
        item = arg(item, 0);
    } else if (pl_tag(item) == FUNCTOR && pl_arity(item) < 2)
        value = pl_arity(item) ? arg(item, 0) : atom(p, "true");
    else
        pl_type(p, "option", item);
    *name = value ? pl_name(item) : NULL;
    return value;
}
static bool switch_value(Pl *p, Term *v, bool *on) {
    *on = has(v, "true", 0) || has(v, "on", 0) || (pl_tag(v) == INTEGER && pl_i64(v) == 1);
    return *on || has(v, "false", 0) || has(v, "off", 0) ||
           (pl_tag(v) == INTEGER && !pl_i64(v)) || pl_type(p, "bool", v);
}
/* An integer that sets a measure. Beyond 64 bits it is more or less than there can be. */
static bool measure(Pl *p, Term *v, int64_t *n) {
    bool big = pl_tag(v) == PL_BIGINT;
    *n = 0;
    if (!big && pl_tag(v) != INTEGER)
        return pl_type(p, "integer", v);
    *n = !big ? pl_i64(v) : *pl_exact_text(p, pl_leaf_atom(v), p->heap) == '-' ? INT64_MIN : INT64_MAX;
    return true;
}
static bool boolean(Term *t) {
    return has(t, "true", 0) || has(t, "false", 0);
}
/* The names that write_term/2 gives to variables. SWI checks each pair
 * before it looks at the rest of the list. */
static bool variable_names(Pl *p, Term *option, Vars *names) {
    Term *list = arg(option, pl_arity(option) - 1), *end = pl_list_tail(list, NULL, pl_swi(p));
    if (!end && !pl_swi(p))
        return pl_domain(p, "write_option", option);
    if (pl_swi(p) ? !end && !pl_acyclic(p, list) : pl_tag(end) == VARIABLE)
        return pl_items(p, list, false, NULL, NULL);
    *names = (Vars){.items = pl_raw(p->heap, sizeof(Variable))};
    for (; pl_is_cell(p, list); list = arg(list, 1)) {
        Term *item = arg(list, 0);
        bool pair = has(item, "=", 2);
        Term *name = pair ? arg(item, 0) : item;
        if (pl_tag(name) == VARIABLE)
            return pl_instantiation(p);
        if (!pair || !is_atom(name))
            return !pl_swi(p) ? pl_domain(p, "write_option", option)
                              : pl_type(p, pair ? "atom" : "variable_assignment", name);
        if (pl_swi(p) && !pl_variable_name(p, pl_name(name)))
            return pl_domain(p, "variable_name", name);
        if (pl_tag(arg(item, 1)) != VARIABLE)
            continue;
        if (names->len == names->cap) {
            size_t cap = names->cap ? 2 * names->cap : 8;
            Variable *grown = pl_raw(p->heap, cap * sizeof(Variable));
            memcpy(grown, names->items, names->len * sizeof(Variable));
            names->items = grown;
            names->cap = cap;
        }
        names->items[names->len++] = (Variable){pl_name(name), arg(item, 1), 0};
    }
    return pl_is_nil(p, list) || pl_type(p, "list", list);
}
static bool iso_write_options(Pl *p, Term *list, PlStyle *style, Vars *names) {
    Term **items = NULL;
    size_t n = 0;
    if (!options(p, list, &items, &n))
        return false;
    for (size_t i = 0; i < n; i++) {
        Term *o = items[i];
        if (has(o, "variable_names", 1)) {
            if (!variable_names(p, o, names))
                return false;
            style->names = names;
            continue;
        }
        bool *field = has(o, "quoted", 1)       ? &style->quoted
                      : has(o, "ignore_ops", 1) ? &style->ignore_ops
                      : has(o, "numbervars", 1) ? &style->numbervars
                                                : NULL;
        if (field && pl_tag(arg(o, 0)) == VARIABLE)
            return pl_instantiation(p);
        if (!field || !boolean(arg(o, 0)))
            return pl_domain(p, "write_option", o);
        *field = has(arg(o, 0), "true", 0);
    }
    style->plain_braces = style->ignore_ops;
    return true;
}
static bool swi_write_options(Pl *p, Term *list, PlStyle *style, Vars *names, bool *hook) {
    static const struct {
        Name name;
        size_t field;
        bool off;
    } switches[] = {{"quoted", offsetof(PlStyle, quoted)},
                    {"ignore_ops", offsetof(PlStyle, ignore_ops)},
                    {"numbervars", offsetof(PlStyle, numbervars)},
                    {"dotlists", offsetof(PlStyle, dotlists)},
                    {"no_lists", offsetof(PlStyle, no_lists)},
                    {"brace_terms", offsetof(PlStyle, plain_braces), true},
                    {"character_escapes", offsetof(PlStyle, literal), true},
                    {"character_escapes_unicode", offsetof(PlStyle, unicode)},
                    {"quote_non_ascii", offsetof(PlStyle, ascii)},
                    {"cycles", offsetof(PlStyle, no_cycles), true},
                    {"partial", offsetof(PlStyle, partial)},
                    {"portray", offsetof(PlStyle, portray)},
                    {"$portrayed", offsetof(PlStyle, portrayed)},
                    {"fullstop", offsetof(PlStyle, full_stop)},
                    {"nl", offsetof(PlStyle, new_line)}};
    static const struct {
        Name name, values, domain;
    } choices[] = {{"spacing", "standard next_argument", "spacing"},
                   {"attributes", "ignore dots write portray", NULL},
                   {"blobs", "portray", NULL},
                   {"module", NULL, NULL},
                   {"float_format", NULL, NULL}};
    Term **items = NULL;
    size_t n = 0;
    if (!options(p, list, &items, &n))
        return false;
    bool braces = false;
    for (size_t i = 0; i < n; i++) {
        Name name;
        Term *v = swi_option(p, items[i], &name);
        if (!v)
            return false;
        for (size_t k = 0; k < sizeof(switches) / sizeof(*switches); k++) {
            bool on;
            if (strcmp(name, switches[k].name))
                continue;
            if (!switch_value(p, v, &on))
                return false;
            *(bool *)((char *)style + switches[k].field) = on != switches[k].off;
            braces |= switches[k].field == offsetof(PlStyle, plain_braces);
        }
        for (size_t k = 0; k < sizeof(choices) / sizeof(*choices); k++) {
            if (strcmp(name, choices[k].name))
                continue;
            if (!is_atom(v))
                return pl_type(p, "atom", v);
            if (choices[k].values && !pl_one_of(choices[k].values, pl_name(v)))
                return choices[k].domain ? pl_domain(p, choices[k].domain, v)
                                         : pl_domain(p, "write_option", list);
            if (!strcmp(name, "spacing"))
                style->spaced = *pl_name(v) == 'n';
            else if (!strcmp(name, "float_format"))
                style->float_format = pl_name(v);
            else if (!strcmp(name, "module"))
                style->module = has(v, "user", 0) ? NULL : pl_name(v);
            else if (!strcmp(name, "attributes"))
                style->attributes = has(v, "ignore", 0) ? NULL : pl_name(v);
        }
        if (!strcmp(name, "$attributes"))
            style->attributed = v;
        else if (!strcmp(name, "$canonical")) {
            PlStyle canonical = pl_canonical_style;
            canonical.literal = style->literal;
            canonical.unicode = style->unicode;
            canonical.portrayed = true;
            *style = canonical;
        }
        if (!strcmp(name, "priority")) {
            int64_t height;
            if (!measure(p, v, &height))
                return false;
            if (height < 0 || height > 1200)
                return pl_domain(p, "operator_priority", v);
            style->priority = (int)height;
        } else if (!strcmp(name, "max_depth")) {
            if (!measure(p, v, &style->depth))
                return false;
        } else if (!strcmp(name, "max_text")) {
            int64_t most;
            if (!measure(p, v, &most))
                return false;
            style->longest = most < 0 ? 0 : (size_t)most + 1;
        } else if (!strcmp(name, "truncated")) {
            bool on;
            if (pl_tag(v) != VARIABLE && !switch_value(p, v, &on))
                return false;
            style->truncated = v;
        } else if (!strcmp(name, "variable_names")) {
            if (!variable_names(p, items[i], names))
                return false;
            style->names = names;
        } else if (!strcmp(name, "portray_goal"))
            *hook = true;
    }
    if (!braces)
        style->plain_braces = style->ignore_ops;
    return true;
}
/* Has the program defined portray/1? */
bool pl_portrays(Pl *p) {
    Pred *hook = pl_pred(p, intern(p, "portray"), 1, false);
    return hook && hook->all.count;
}
/* Write with the options of write_term/2. HOOK tells that they ask for a goal
 * and nothing was written. */
bool pl_write_with(Pl *p, PlText *out, Term *value, Term *opts, bool *hook) {
    Vars names = {0};
    PlStyle style = pl_flagged(p, (PlStyle){.priority = 1200, .unicode = true});
    if (!swi_write_options(p, opts, &style, &names, hook))
        return false;
    *hook = *hook || (style.portray && pl_portrays(p)) || pl_wants_attributes(p, &style);
    return !*hook && pl_write(p, out, NULL, value, &style);
}
static bool output_term(Pl *p, Term *ref, Term *value, Term *opts, PlStyle style, Term *told) {
    Vars names = {0};
    bool hook = false;
    style = pl_flagged(p, style);
    if (pl_swi(p) && !swi_write_options(p, opts, &style, &names, &hook))
        return false;
    Stream *s = selected(p, ref, false, 0);
    if (!s || (!pl_swi(p) && opts && !iso_write_options(p, opts, &style, &names)))
        return false;
    if (told)
        style.truncated = told;
    if (!style.portrayed &&
        (hook || (style.portray && pl_portrays(p)) || pl_wants_attributes(p, &style))) {
        p->handed_on = s->input.at.column + 1;
        return false;
    }
    /* The plain operations bind nothing. */
    if (style.truncated && !told) {
        p->handed_on = s->input.at.column + 1;
        return false;
    }
    PlText text = {0};
    return pl_finish_text(p, s, &text, pl_write(p, &text, s, value, &style));
}
/* The width of a term is the column its text ends in. */
static bool written_length(Pl *p, Term *value, Term *length, Term *opts) {
    PlStyle style = pl_flagged(p, (PlStyle){.priority = 1200, .unicode = true});
    Vars names = {0};
    bool hook;
    int64_t most = INT64_MAX;
    Term **items;
    size_t n;
    if (!swi_write_options(p, opts, &style, &names, &hook) || !options(p, opts, &items, &n))
        return false;
    for (size_t i = 0; i < n; i++) {
        Name name;
        Term *v = swi_option(p, items[i], &name);
        if (strcmp(name, "max_length") || most != INT64_MAX)
            continue;
        if (!measure(p, v, &most))
            return false;
    }
    style.new_line = style.full_stop = false;
    PlText text = {0};
    PlPosition at = {0};
    bool ok = pl_write(p, &text, NULL, value, &style);
    pl_advance(&at, text.bytes, text.len);
    pl_drop(text.bytes);
    return ok && (int64_t)at.column <= most && unify(p, length, integer(p, (int64_t)at.column));
}
static bool formatted_output(Pl *p, Term *dest, Term *format, Term *values) {
    bool memory = dest && sink(dest);
    Stream *s = memory ? NULL : pl_output_stream(p, captured(p, dest));
    if (!s && !memory)
        return false;
    while (has(values, ":", 2))
        values = arg(values, 1);
    PlText text = {0};
    /* The columns are those of the stream, if it knows its position. */
    bool ok = pl_format(p, &text, s && !s->unplaced ? s->input.at : (PlPosition){0},
                        s ? &s->locale : NULL, format, values, &p->handed_on);
    if (s && !p->handed_on)
        return pl_finish_text(p, s, &text, ok);
    ok = ok && deliver(p, dest, text.bytes, text.len);
    pl_drop(text.bytes);
    return ok;
}
bool pl_io(Pl *p, Goal *g, bool *found) {
    Term *t = deref(g->term);
    Term *x = pl_arity(t) ? arg(t, 0) : NULL, *y = pl_arity(t) > 1 ? arg(t, 1) : NULL;
    *found = true;
    if (pl_swi(p) && has(t, "write_length", 3))
        return written_length(p, x, y, arg(t, 2));
    if (pl_swi(p) && has(t, "fast_term_serialized", 2))
        return pl_record(p, x, y, NULL, pl_tag(y) != VARIABLE);
    if (pl_swi(p) && (has(t, "fast_read", 2) || has(t, "fast_write", 2))) {
        bool read = has(t, "fast_read", 2);
        Stream *s = selected(p, x, read, 1);
        if (!s || (read && !pl_begin_reading(p, s, captured(p, x), true)))
            return false;
        if (read && pl_peek(&s->input, 0) == EOF)
            return pl_end_reading(p, s, true) && unify(p, y, atom(p, "end_of_file"));
        return pl_record(p, y, NULL, s, read);
    }
    if (pl_swi(p) && has(t, "format", 1))
        return formatted_output(p, NULL, x, nil(p));
    if (pl_swi(p) && has(t, "format", 2))
        return formatted_output(p, NULL, x, y);
    if (pl_swi(p) && has(t, "format", 3))
        return formatted_output(p, x, y, arg(t, 2));
    if (pl_arity(t) == 1 || pl_arity(t) == 2) {
        static const struct {
            Name name;
            PlStyle style;
        } writers[] = {
            {"write", {.numbervars = true, .priority = 1200}},
            {"writeq", {.quoted = true, .numbervars = true, .priority = 1200}},
            {"print",
             {.quoted = true, .numbervars = true, .portray = true, .unicode = true, .priority = 1200}},
            {"writeln", {.numbervars = true, .new_line = true, .priority = 1200}}};
        if (!strcmp(pl_name(t), "write_canonical")) {
            PlStyle style = pl_canonical_style;
            style.ascii = style.letters = pl_swi(p);
            return output_term(p, y ? x : NULL, y ? y : x, NULL, style, NULL);
        }
        for (size_t i = 0; i < (pl_swi(p) ? 4 : 2); i++)
            if (!strcmp(pl_name(t), writers[i].name))
                return output_term(p, y ? x : NULL, y ? y : x, NULL, writers[i].style, NULL);
    }
    if (pl_arity(t) == 2 || pl_arity(t) == 3) {
        Term *stream = pl_arity(t) == 3 ? x : NULL, *v = stream ? y : x,
             *o = stream ? arg(t, 2) : y;
        if (!strcmp(pl_name(t), "write_term"))
            return output_term(p, stream, v, o, (PlStyle){.priority = 1200, .unicode = pl_swi(p)},
                               NULL);
    }
    if (pl_swi(p) && has(t, "$write_term", 4))
        return output_term(p, x, y, arg(t, 2), (PlStyle){.priority = 1200, .unicode = true},
                           arg(t, 3));
    *found = false;
    return false;
}
