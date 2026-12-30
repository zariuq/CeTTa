#include "streams.h"
#include "cells.h"

/* Terms are read from streams and from texts. The reader makes cells of them.
 * They become atoms together with all else that a program wants to know. */
typedef enum {
    VARIABLES,
    NAMES,
    SINGLETONS,
    POSITION,
    POSITIONS,
    COMMENTS,
    QUOTATIONS,
    PARTS
} Part;
static const Name parts[PARTS] = {"variables",         "variable_names", "singletons",      "term_position",
                                  "subterm_positions", "comments",       "quasi_quotations"};
typedef struct {
    Part part;
    Atom *to;
} Wanted;
typedef struct {
    PlReading reading;
    Name errors;    /* what to do about a syntax error */
    bool cycles;    /* @(Template, Equations) stands for a term that contains itself */
    bool all_variables;
    bool may_be_empty;
    Atom *warning, *expansion;
    Wanted *wanted;
    size_t n, room;
} Request;

/* What an operation without options asks for. */
static Request plain(Pl *p) {
    Name module = pl_syntax_module(p);
    return (Request){
        .reading = {.syntax = pl_read_syntax(p, module), .module = module}, .errors = "error"};
}
/* In SWI the last one of several equal options counts. */
static void want(Pl *p, Request *q, Part part, Atom *to) {
    for (size_t i = 0; pl_swi(p) && i < q->n; i++)
        if (q->wanted[i].part == part) {
            q->wanted[i].to = to;
            return;
        }
    PUSH_TEMP(q->wanted, q->n, q->room, ((Wanted){part, to}));
}
static bool iso_options(Pl *p, Atom *list, Request *q) {
    if (!pl_whole_options(p, list))
        return false;
    PlListWalk walk = pl_walk_list(list);
    for (Atom *item; pl_next_item(p, &walk, &item) == PL_ITEM;) {
        Atom *option = pl_value(p, item);
        Part part = VARIABLES;
        while (part <= SINGLETONS && !pl_has(option, parts[part], 1))
            part++;
        PlListWalk value = pl_walk_list(part <= SINGLETONS ? pl_part(p, option, 0) : item);
        if (part > SINGLETONS || pl_list_end(p, &value) == PL_NO_LIST)
            return pl_atom_domain(p, "read_option", item);
        want(p, q, part, value.whole);
    }
    return true;
}
/* An operation ignores the names that it does not know. What a name may stand
 * for matters when the whole list has been read. */
static bool swi_options(Pl *p, Atom *list, Request *q) {
    static const struct {
        Name name, values;
    } choices[] = {{"double_quotes", "atom codes chars string"},
                   {"back_quotes", "codes chars string symbol_char"},
                   {"unicode_atoms", "accept reject error nfc"},
                   {"syntax_errors", NULL},
                   {"module", NULL}};
    enum { CHOICES = sizeof(choices) / sizeof(*choices) };
    PlSyntax *syntax = &q->reading.syntax;
    Name *fields[CHOICES] = {&syntax->double_quotes, &syntax->back_quotes,
                             &syntax->unicode_atoms, &q->errors, NULL};
    Atom *chosen[CHOICES] = {0}, *option, *v, *prefix = NULL, *escapes = NULL;
    PlListWalk walk = pl_walk_list(list);
    Name name;
    while ((v = pl_next_option(p, &walk, &option, &name))) {
        if (!strcmp(name, "character_escapes"))
            escapes = v;
        else if (!strcmp(name, "var_prefix"))
            prefix = v;
        else if (!strcmp(name, "cycles") && !pl_switch(p, v, &q->cycles))
            return false;
        for (Part part = 0; part < PARTS; part++)
            if (!strcmp(name, parts[part])) {
                if (pl_value(p, option)->kind == ATOM_SYMBOL)
                    return pl_atom_type(p, "option", option);
                want(p, q, part, v);
            }
        for (size_t i = 0; i < CHOICES; i++)
            if (!strcmp(name, choices[i].name)) {
                if (v->kind != ATOM_SYMBOL)
                    return pl_atom_type(p, "atom", v);
                chosen[i] = v;
            }
    }
    if (p->error)
        return false;
    if (chosen[CHOICES-1]) {
        Name module = pl_module_name(p, chosen[CHOICES-1]);
        if (pl_module_exists(p, module)) {
            Name unicode = syntax->unicode_atoms;
            *syntax = *pl_module_syntax(p, module);
            syntax->unicode_atoms = unicode;
        }
    }
    if (prefix && !pl_var_prefix(p, prefix, &syntax->var_prefix))
        return false;
    if (escapes) {
        bool on;
        if (!pl_switch(p, escapes, &on))
            return false;
        syntax->no_escapes = !on;
    }
    for (size_t i = 0; !p->error && i < CHOICES; i++) {
        Name word = chosen[i] ? pl_symbol_spelling(p, atom_symbol_current_id(chosen[i])) : NULL;
        if (word && choices[i].values && !pl_one_of(choices[i].values, word))
            return pl_atom_domain(p, choices[i].name, chosen[i]);
        if (word && fields[i])
            *fields[i] = word;
        else if (word)
            q->reading.module = pl_module_name(p, chosen[i]);
    }
    if (p->error || !pl_unicode_policy(p, syntax->unicode_atoms))
        return false;
    for (size_t i = 0; i < q->n; i++) {
        q->reading.places |= q->wanted[i].part == POSITIONS;
        q->reading.comments |= q->wanted[i].part == COMMENTS;
        q->reading.collect_quotes |= q->wanted[i].part == QUOTATIONS;
        q->all_variables |= q->wanted[i].part == VARIABLES;
        if (q->wanted[i].part == SINGLETONS && pl_has(q->wanted[i].to, "warning", 0)) {
            q->warning = pl_new_variable(p, &p->run.scan->terms, &(PlMade){0});
            q->wanted[i].to = q->warning;
        }
    }
    return !p->error;
}
static bool read_options(Pl *p, Atom *list, Request *q) {
    return pl_swi(p) ? swi_options(p, list, q) : iso_options(p, list, q);
}

static bool solved(Pl *p, Term **term) {
    if (!has(*term, "@", 2))
        return true;
    Term **equations;
    size_t n;
    if (!pl_items(p, arg(*term, 1), false, &equations, &n))
        return false;
    for (size_t i = 0; i < n; i++) {
        if (!has(equations[i], "=", 2))
            return pl_type(p, "equation", equations[i]);
        if (!unify(p, arg(equations[i], 0), arg(equations[i], 1)))
            return false;
    }
    *term = arg(*term, 0);
    return true;
}
/* What was read besides the term, or NULL where nothing can be said. */
static Term *found(Pl *p, const Request *q, const Vars *vars, bool text, Part part) {
    switch (part) {
    case POSITION:
        if (!text)
            return pl_position(p, q->reading.at);
        if (!q->reading.places || q->reading.at[1] <= 1)
            return NULL;
        return pl_position(p, (uint64_t[]){q->reading.at[0], q->reading.at[1] - 1,
                                           q->reading.at[2], q->reading.at[3]});
    case POSITIONS: return q->reading.place;
    case COMMENTS: return q->reading.found;
    case QUOTATIONS: return vars->quotations ? vars->quotations : nil(p);
    case NAMES: return pl_variable_names(p, vars, false);
    default: break;
    }
    Term *list = nil(p);
    for (size_t i = vars->len; i; i--) {
        Variable x = vars->items[i - 1];
        if (part == VARIABLES)
            list = cons(p, x.var, list);
        else if ((q->all_variables || strcmp(x.name, "_")) && x.uses == 1)
            list = cons(p, binary(p, "=", atom(p, x.name), x.var), list);
    }
    return list;
}
/* The next term of the stream S, or without one the only term of the text IN. */
static bool read_into(Pl *p, Stream *s, Input *in, Request *q, Atom *to) {
    Mark before = mark(p);
    Vars vars = {0};
    q->reading.stream = s;
    Term *value = pl_read_with(p, in, &vars, &q->reading);
    while (!(s && s->buffer.failed) && pl_malformed(p) && strcmp(q->errors, "error")) {
        if (strcmp(q->errors, "quiet"))
            pl_diagnostic(p, in);
        p->error = NULL;
        vars.len = 0;
        if (strcmp(q->errors, "dec10"))
            break;
        value = pl_read_with(p, in, &vars, &q->reading);
    }
    /* Where the system gives nothing, the text ends too early. */
    bool failed = s && s->buffer.failed;
    if (failed)
        p->error = NULL;
    if (!s)
        q->reading.at[3] = q->reading.at[0];
    if (failed || (!value && !p->error && !in->error_line)) {
        if (s ? pl_end_reading(p, s, true) : q->may_be_empty) {
            value = atom(p, "end_of_file");
            /* SWI locates the synthetic token at the last character.
             * The byte offset is the position after the input. */
            if (pl_swi(p)) {
                int64_t start = (int64_t)q->reading.at[0] - 1;
                q->reading.at[0] = (uint64_t)start;
                --q->reading.at[2];
                if (q->reading.places)
                    q->reading.place = binary(p, "-", integer(p, start),
                                              integer(p, start + (int64_t)strlen("end_of_file")));
            }
        } else if (!s)
            p->error = binary(p, "error", unary(p, "syntax_error", atom(p, "end_of_string")),
                              binary(p, "string", pl_string_text(p, ""), integer(p, 0)));
    }
    bool ok = value && !p->error && (!q->cycles || solved(p, &value));
    bool expand = vars.quotations && !q->reading.collect_quotes;
    Atom *packet = NULL, *pattern = NULL, *checks = NULL;
    if (ok) {
        Atom **dest = pl_raw(&p->scratch, (q->n + 1) * sizeof(*dest));
        Term **terms = pl_raw(&p->scratch, (q->n + 1) * sizeof(*terms));
        size_t n = 1;
        *dest = to;
        *terms = value;
        for (size_t i = 0; i < q->n; i++) {
            Part part = q->wanted[i].part;
            terms[n] = found(p, q, &vars, !s, part);
            if (!terms[n])
                continue;
            dest[n] = q->wanted[i].to;
            if (expand && (part == VARIABLES || part == SINGLETONS)) {
                dest[n] = pl_new_variable(p, &p->run.scan->terms, &(PlMade){0});
                Atom *check = pl_term(p, "=", q->wanted[i].to, dest[n]);
                checks = checks ? pl_term(p, ",", checks, check) : check;
            }
            ++n;
        }
        if (vars.attributes || expand) {
            /* Attach attributes before unification. Keep the term and
             * each quotation in the same activation, including variable
             * names written after the quotation. */
            packet = pl_new_variable(p, &p->run.scan->terms, &(PlMade){0});
            Term *pair = pl_list(p, terms, n);
            if (expand)
                pair = binary(p, "-", pair, vars.quotations);
            if (vars.attributes)
                pair = binary(p, "-", pair, vars.attributes);
            ok = pl_match_terms(p, &packet, &pair, 1, NULL);
            if (ok)
                pattern = pl_atom_list(p, dest, n, NULL);
        } else
            ok = pl_match_terms(p, dest, terms, n, NULL);
        if (ok && in->assigns && pl_swi(p))
            pl_note_assignments(p, value);
    }
    p->read_text = false;
    pl_drop(vars.items);
    if (!p->error)
        pl_reset(p, before);
    if (ok && packet) {
        Atom *values = pl_value(p, packet);
        if (vars.attributes) {
            Atom *waits;
            values = pl_without_waiting(p, values, &waits);
            pl_wait_again(p, waits, false);
        }
        if (expand) {
            /* SWI matches the result, positions and dictionary before
             * calling the syntax predicate. Its output can be prebound.
             * The variable and singleton lists are checked afterwards. */
            if (!meet(p, pattern, pl_part(p, values, 0)))
                return false;
            Atom *module = pl_module_atom(p, q->reading.module);
            Atom *do_it = pl_term(p, "$expand_quotations", module, pl_part(p, values, 1));
            Atom *where = pl_term(p, ":", pl_symbol_atom(p, "quasi_quotations"), do_it);
            q->expansion = checks ? pl_term(p, ",", where, checks) : where;
            return true;
        }
        return meet(p, pattern, values);
    }
    return ok;
}
/* Run the message hooks on the actual term and its named variables.
 * The parser has released its temporary syntax before any hook runs. */
static bool reported(Pl *p, const PlCall *call, Request *q, Atom *term, bool ok) {
    Atom *after = q->expansion;
    if (ok && q->warning && !cetta_term_is_nil(pl_scan_resolve(p, q->warning), p->lists)) {
        Atom *notice = pl_term(p, "$singleton_warning", term, q->warning);
        after = after ? pl_term(p, ",", after, notice) : notice;
    }
    return ok && (!after || pl_replace_call(p, call, after));
}
/* read/1,2, and with a variant read_term/2,3, which have options. */
bool pl_read_term(Pl *p, const PlCall *call) {
    bool options = call->signature->variant, given = call->signature->arity > 1u + options;
    Atom *x = given ? call->args[0] : NULL, *const *args = call->args + given;
    Stream *s = pl_select_stream(p, x, true, 0);
    if (!s || !pl_begin_reading(p, s, x, true))
        return false;
    Request q = plain(p);
    if (s->unicode_atoms)
        q.reading.syntax.unicode_atoms = s->unicode_atoms;
    bool ok = (!options || read_options(p, args[1], &q)) && read_into(p, s, &s->input, &q, args[0]);
    pl_drop(q.wanted);
    return reported(p, call, &q, args[0], ok);
}

/* A text needs no full stop. */
static bool read_text(Pl *p, CettaText text, Request *q, Atom *to) {
    PlBuffer whole = {.bytes = (char *)text.bytes, .held = text.len, .room = text.len, .ended = true};
    Input in = {.buffer = &whole, .at.line = 1, .term_text = true};
    bool ok = read_into(p, NULL, &in, q, to);
    pl_drop(q->wanted);
    return ok;
}
static bool atom_to_term(Pl *p, const PlCall *call) {
    Request q = plain(p);
    CettaText text;
    if (!pl_argument_text(p, call->args[0], PL_TEXT_NUMBER | PL_TEXT_LIST, "string", &text))
        return false;
    PlListWalk names = pl_walk_list(call->args[2]);
    if (pl_list_end(p, &names) == PL_NO_LIST)
        return pl_atom_type(p, "list", call->args[2]);
    want(p, &q, NAMES, call->args[2]);
    return reported(p, call, &q, call->args[1], read_text(p, text, &q, call->args[1]));
}
static bool term_from_atom(Pl *p, const PlCall *call) {
    Request q = plain(p);
    q.may_be_empty = true;
    CettaText text;
    if (!pl_argument_text(p, call->args[0], PL_TEXT_LIST, "string", &text))
        return false;
    if (read_options(p, call->args[2], &q)) {
        bool ok = read_text(p, text, &q, call->args[1]);
        return reported(p, call, &q, call->args[1], ok);
    }
    pl_drop(q.wanted);
    return false;
}
/* A term and its text, which with a variant is a string. */
static bool term_text(Pl *p, const PlCall *call) {
    Atom *x = call->args[0], *to = call->args[1];
    if (pl_scan_resolve(p, to)->kind != ATOM_VAR) {
        Request q = plain(p);
        CettaText text;
        return pl_argument_text(p, to, PL_TEXT_NUMBER | PL_TEXT_LIST, "string", &text) &&
               reported(p, call, &q, x, read_text(p, text, &q, x));
    }
    Mark before = mark(p);
    Atom *value = pl_ordered_image(p, x);
    bool open = atom_has_vars(value);
    if (open)
        p->run.scan->printed = true;
    PlStyle style = pl_flagged(p, (PlStyle){.quoted = true, .priority = 1200});
    PlText out = {0};
    bool ok = pl_write(p, &out, NULL, pl_output_term(p, NULL, value, open), &style) &&
              meet(p, to, pl_text_atom(p, call->signature->variant, out.bytes, out.len));
    pl_drop(out.bytes);
    if (!p->error)
        pl_reset(p, before);
    return ok;
}
static bool quotation_syntax(Pl *p, const PlCall *call) {
    Atom *module = pl_value(p, call->args[0]), *name = pl_value(p, call->args[1]);
    if (module->kind != ATOM_SYMBOL || name->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", module->kind == ATOM_SYMBOL ? name : module);
    Pred *pred = pl_pred_in(p, pl_module_name(p, module), pl_symbol_spelling(p, atom_symbol_register_id(name)),
                            4, true);
    pred->quasi_syntax = true;
    return true;
}

const PlSignature pl_reading_operations[] = {
    {"$quotation_syntax", 2, PL_COMMAND, .holds = quotation_syntax},
    {"atom_to_term", 3, PL_PAUSES, .holds = atom_to_term},
    {"read_term_from_atom", 3, PL_PAUSES, .holds = term_from_atom},
    {"term_to_atom", 2, PL_PAUSES, .holds = term_text},
    {"term_string", 2, PL_PAUSES, .holds = term_text, .variant = 1},
    {0}};
