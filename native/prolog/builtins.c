#include "activation.h"
#include "term_tests.generated.h"

static bool repeat(Pl *p, const PlCall *call) {
    pl_further(p, call, 0);
    return true;
}
static bool halt(Pl *p, const PlCall *call) {
    int64_t status = 0;
    if (call->signature->arity && !pl_exit_status(p, call->args[0], &status))
        return false;
    p->exit_code = (int)status;
    p->halt = true;
    return true;
}
/* '$end'(+Status): the program ends at once. Nothing is cleaned up, and nobody can
 * catch it. */
bool pl_end(Pl *p, const PlCall *call) {
    return p->ends = halt(p, call);
}
/* '$ending': from now on the ball of halt/1 ends the thread that gets it, and no more. */
bool pl_ending(Pl *p, const PlCall *call) {
    (void)call;
    return p->ending = true;
}
/* An imported predicate stays where it is defined. Only the import ends. */
static bool abolish(Pl *p, const PlCall *call) {
    Pred *pred = pl_indicated(p, NULL, call->args[0], false);
    if (!pred)
        return !p->error;
    if (pred->imported) {
        pl_drop_import(p, pred);
        return true;
    }
    if (pred->marks & PL_THREAD_LOCAL)
        return pl_atom_permission(p, "modify", "thread_local_procedure", pl_owner_atom(p, pred));
    if (pred->defined && !pred->dynamic && (!pl_swi(p) || p->iso))
        return pl_atom_permission(p, "modify", "static_procedure", pl_owner_atom(p, pred));
    pl_abolish(p, pred);
    return true;
}
static bool declare_operators(Pl *p, const PlCall *call) {
    return pl_define_operators(p, pl_syntax_module(p), call->args);
}
static const PlSignature predicates[] = {{"subsumes_term", 2},
                                         {"term_variables", 2},
                                         {"arg", 3},
                                         {"functor", 3},
                                         {"=..", 2},
                                         {"sort", 2},
                                         {"keysort", 2},
                                         {"false", 0},
                                         {"call", 2},
                                         {"call", 3},
                                         {"call", 4},
                                         {"call", 5},
                                         {"call", 6},
                                         {"call", 7},
                                         {"call", 8},
                                         {"is", 2},
                                         {"=:=", 2},
                                         {"=\\=", 2},
                                         {"<", 2},
                                         {"=<", 2},
                                         {">", 2},
                                         {">=", 2},
                                         {"atom_length", 2, PL_COMMAND, .holds = pl_text_length},
                                         {"atom_concat", 3, PL_ANSWERS, .holds = pl_text_concat},
                                         {"sub_atom", 5, PL_ANSWERS, .holds = pl_text_slice},
                                         {"atom_chars", 2, PL_COMMAND, .holds = pl_text_items},
                                         {"atom_codes", 2, PL_COMMAND, .holds = pl_text_items,
                                          .variant = PL_CODES},
                                         {"char_code", 2, PL_COMMAND, .holds = pl_char_code},
                                         {"number_chars", 2, PL_COMMAND, .holds = pl_text_items,
                                          .variant = PL_NUMBERS},
                                         {"number_codes", 2, PL_COMMAND, .holds = pl_text_items,
                                          .variant = PL_NUMBERS | PL_CODES},
                                         {"current_prolog_flag", 2, PL_ANSWERS, .holds = pl_current_flags},
                                         {"set_prolog_flag", 2, PL_PAUSES, .holds = pl_set_flag},
                                         {"current_predicate", 1, PL_ANSWERS, .holds = pl_current_predicates, .caller = true},
                                         {"retractall", 1},
                                         {"current_op", 3, PL_ANSWERS, .holds = pl_current_operators},
                                         {"char_conversion", 2, PL_COMMAND, .holds = pl_convert_character},
                                         {"current_char_conversion", 2, PL_ANSWERS, .holds = pl_current_conversions},
                                         {"open", 3, PL_PAUSES, .holds = pl_open_file},
                                         {"open", 4, PL_PAUSES, .holds = pl_open_file},
                                         {"close", 1, PL_PAUSES, .holds = pl_close_file},
                                         {"close", 2, PL_PAUSES, .holds = pl_close_file},
                                         {"stream_property", 2, PL_ANSWERS, .holds = pl_stream_property},
                                         {"set_stream_position", 2, PL_COMMAND, .holds = pl_set_stream_position},
                                         {"current_input", 1, PL_COMMAND, .holds = pl_current_stream, .variant = true},
                                         {"current_output", 1, PL_COMMAND, .holds = pl_current_stream},
                                         {"set_input", 1, PL_COMMAND, .holds = pl_set_current_stream, .variant = true},
                                         {"set_output", 1, PL_COMMAND, .holds = pl_set_current_stream},
                                         {"nl", 1, PL_COMMAND, .holds = pl_new_line},
                                         {"at_end_of_stream", 0, PL_COMMAND, .holds = pl_at_end_of_stream},
                                         {"at_end_of_stream", 1, PL_COMMAND, .holds = pl_at_end_of_stream},
                                         {"flush_output", 0, PL_COMMAND, .holds = pl_flush_output},
                                         {"flush_output", 1, PL_COMMAND, .holds = pl_flush_output},
                                         {"get_char", 1, PL_COMMAND, .holds = pl_take_character, .variant = PL_CHARACTER},
                                         {"get_char", 2, PL_COMMAND, .holds = pl_take_character, .variant = PL_CHARACTER},
                                         {"get_byte", 1, PL_COMMAND, .holds = pl_take_character, .variant = PL_BYTE},
                                         {"get_byte", 2, PL_COMMAND, .holds = pl_take_character, .variant = PL_BYTE},
                                         {"get_code", 1, PL_COMMAND, .holds = pl_take_character, .variant = PL_CODE},
                                         {"get_code", 2, PL_COMMAND, .holds = pl_take_character, .variant = PL_CODE},
                                         {"peek_char", 1, PL_COMMAND, .holds = pl_take_character,
                                          .variant = PL_CHARACTER | PL_LOOKS},
                                         {"peek_char", 2, PL_COMMAND, .holds = pl_take_character,
                                          .variant = PL_CHARACTER | PL_LOOKS},
                                         {"peek_byte", 1, PL_COMMAND, .holds = pl_take_character,
                                          .variant = PL_BYTE | PL_LOOKS},
                                         {"peek_byte", 2, PL_COMMAND, .holds = pl_take_character,
                                          .variant = PL_BYTE | PL_LOOKS},
                                         {"peek_code", 1, PL_COMMAND, .holds = pl_take_character,
                                          .variant = PL_CODE | PL_LOOKS},
                                         {"peek_code", 2, PL_COMMAND, .holds = pl_take_character,
                                          .variant = PL_CODE | PL_LOOKS},
                                         {"put_char", 1, PL_COMMAND, .holds = pl_give_character, .variant = PL_CHARACTER},
                                         {"put_char", 2, PL_COMMAND, .holds = pl_give_character, .variant = PL_CHARACTER},
                                         {"put_byte", 1, PL_COMMAND, .holds = pl_give_character, .variant = PL_BYTE},
                                         {"put_byte", 2, PL_COMMAND, .holds = pl_give_character, .variant = PL_BYTE},
                                         {"put_code", 1, PL_COMMAND, .holds = pl_give_character, .variant = PL_CODE},
                                         {"put_code", 2, PL_COMMAND, .holds = pl_give_character, .variant = PL_CODE},
                                         {"read", 1, PL_PAUSES, .holds = pl_read_term},
                                         {"read", 2, PL_PAUSES, .holds = pl_read_term},
                                         {"write", 2},
                                         {"writeq", 2},
                                         {"write_canonical", 2},
                                         {"read_term", 2, PL_PAUSES, .holds = pl_read_term, .variant = 1},
                                         {"read_term", 3, PL_PAUSES, .holds = pl_read_term, .variant = 1},
                                         {"write_term", 2},
                                         {"write_term", 3},
                                         {"true", 0},
                                         {"fail", 0},
                                         {"!", 0},
                                         {",", 2},
                                         {";", 2},
                                         {"->", 2},
                                         {"call", 1},
                                         {"\\+", 1},
                                         {"catch", 3},
                                         {"throw", 1},
                                         {"repeat", 0, PL_ANSWERS, .holds = repeat},
                                         {"once", 1},
                                         {"findall", 3},
                                         {"bagof", 3},
                                         {"setof", 3},
                                         {"=", 2},
                                         {"\\=", 2},
                                         {"unify_with_occurs_check", 2},
                                         {"==", 2},
                                         {"\\==", 2},
                                         {"@<", 2},
                                         {"@=<", 2},
                                         {"@>", 2},
                                         {"@>=", 2},
                                         {"compare", 3},
#define TERM_SIGNATURE(key, id, name) {name, 1},
                                         CESTA_TABLE_Operations_ROWS(TERM_SIGNATURE)
#undef TERM_SIGNATURE
                                         {"copy_term", 2},
                                         {"halt", 0, PL_PAUSES, .holds = halt},
                                         {"halt", 1, PL_PAUSES, .holds = halt},
                                         {"asserta", 1},
                                         {"assertz", 1},
                                         {"retract", 1},
                                         {"abolish", 1, PL_PAUSES, .holds = abolish},
                                         {"clause", 2},
                                         {"write", 1},
                                         {"writeq", 1},
                                         {"write_canonical", 1},
                                         {"nl", 0, PL_COMMAND, .holds = pl_new_line},
                                         {"op", 3, PL_COMMAND, .holds = declare_operators},
                                         {"phrase", 2},
                                         {"phrase", 3}};
enum { ISO_PREDICATES = sizeof(predicates) / sizeof(*predicates) };
/* WG17 resolution A1 (2024). These introduce directives and rules.
 * A program cannot define them, but neither is a callable built-in. */
static const PlSignature syntax[] = {{":-", 1}, {":-", 2}, {"-->", 2}};
enum { ISO_NAMES = ISO_PREDICATES + sizeof(syntax) / sizeof(*syntax) };
/* The last of each table belong to the grammars of ISO/IEC TS 13211-3.
 * The strict profile keeps to the first part of the standard. */
enum { GRAMMAR_PREDICATES = 2, GRAMMAR_SYNTAX = 1 };
static uint32_t predicate_count(const Pl *p) {
    return ISO_PREDICATES - (p->strict ? GRAMMAR_PREDICATES : 0);
}
static uint32_t name_count(const Pl *p) {
    return ISO_NAMES - (p->strict ? GRAMMAR_SYNTAX : 0);
}

/* Character, code, number and atom relations require no program lookup
 * or access to streams. Use the same signatures for recognition before a
 * session exists and for execution once it has been opened. */
bool pl_iso_text_relation(const char *name, size_t arity) {
    for (size_t i = 0; i < ISO_PREDICATES; ++i) {
        const PlSignature *s = &predicates[i];
        if (s->arity == arity &&
            (s->holds == pl_text_length || s->holds == pl_text_items ||
             s->holds == pl_text_concat || s->holds == pl_text_slice ||
             s->holds == pl_char_code) && !strcmp(s->name, name))
            return true;
    }
    return false;
}
/* They are numbered from 1 on. Those of SWI-Prolog's profile have higher
 * numbers. FLAGGED: no user file can define it. NO_BUILTIN: it is only flagged. */
enum { FLAGGED = 1 << 30, NO_BUILTIN = 1 << 29 };
static const PlSignature *numbered(uint32_t kind) {
    uint32_t number = kind & (NO_BUILTIN - 1);
    if (number <= ISO_PREDICATES)
        return &predicates[number - 1];
    return number <= ISO_NAMES ? &syntax[number - ISO_PREDICATES - 1] : pl_swi_signature(number);
}
/* Where the kind of a name stands, or a free place with 0. */
static uint32_t *place(Pl *p, Name name, unsigned arity) {
    uint32_t i = arity;
    for (const char *c = name; *c; ++c)
        i = (i ^ (unsigned char)*c) * UINT32_C(16777619);
    for (i ^= i >> 16;; ++i) {
        uint32_t *at = &p->builtins[i % PL_BUILTIN_PLACES];
        const PlSignature *s = *at ? numbered(*at) : NULL;
        if (!s || (s->arity == arity && !strcmp(s->name, name)))
            return at;
    }
}
static void enter(Pl *p, const PlSignature *s, uint32_t otherwise, uint32_t flag) {
    uint32_t *at = place(p, s->name, s->arity);
    *at = (*at ? *at : otherwise) | flag;
}
/* The first signature that a name has counts. */
void pl_enter_builtins(Pl *p) {
    bool swi = pl_swi(p);
    const PlSignature *s;
    for (uint32_t i = 0; i < predicate_count(p); ++i)
        enter(p, &predicates[i], i + 1, swi ? 0 : FLAGGED);
    for (uint32_t i = ISO_PREDICATES + 1; !swi && i <= name_count(p); ++i)
        enter(p, numbered(i), i | NO_BUILTIN, FLAGGED);
    for (uint32_t i = 0; swi && (s = pl_swi_next(&i));)
        enter(p, s, i, 0);
    for (uint32_t i = 0; swi && (s = pl_swi_flagged(&i));)
        enter(p, s, i | NO_BUILTIN, FLAGGED);
}
/* Every goal that is called through a variable asks this again. NAME is
 * interned, so its address tells it from all others. */
static uint32_t kind(Pl *p, Name name, unsigned arity) {
    uint64_t key = (uint64_t)(uintptr_t)name << 3 | arity;
    uint32_t found = 0;
    if (arity >= 8)
        return *place(p, name, arity);
    if (!cetta_u64_index_find(&p->kinds, key, &found)) {
        found = *place(p, name, arity);
        (void)cetta_u64_index_insert(&p->kinds, key, found);
    }
    return found;
}
bool pl_fixed_name(Pl *p, Name name, unsigned arity) {
    return kind(p, name, arity) & FLAGGED;
}
/* Is it a predicate of the ISO standard? */
bool pl_known(Pl *p, Name name, unsigned arity) {
    uint32_t number = kind(p, name, arity) & ~(uint32_t)FLAGGED;
    return number && number <= ISO_PREDICATES;
}
const PlSignature *pl_signature(Pl *p, Name name, unsigned arity) {
    uint32_t found = kind(p, name, arity);
    return found && !(found & NO_BUILTIN) ? numbered(found) : NULL;
}
PlCommand pl_command(Pl *p, Name name, unsigned arity) {
    const PlSignature *s = pl_signature(p, name, arity);
    return s ? (PlCommand)s->kind : PL_NO_COMMAND;
}
PlOperation pl_operation(Pl *p, Name name, unsigned arity) {
    const PlSignature *s = pl_signature(p, name, arity);
    return s ? s->run : NULL;
}
/* The built-ins of the profile that the program has not defined itself, one after
 * the other. AT is 0 at first. */
bool pl_next_builtin(Pl *p, uint32_t *at, Name *name, unsigned *arity) {
    for (;;) {
        bool iso = *at < predicate_count(p);
        if (*at == predicate_count(p))
            *at = 0;
        const PlSignature *s = iso ? &predicates[(*at)++] : pl_swi(p) ? pl_swi_next(at) : NULL;
        if (!s)
            return false;
        *name = intern(p, s->name);
        *arity = s->arity;
        const Pred *pred = pl_pred(p, *name, *arity, false);
        if (!pred || !pred->defined)
            return true;
    }
}
/* The predicate Name/Arity, or if NONTERMINALS can be named Name//Arity. NULL
 * without an error means that there is none. */
static Atom *read_indicator(Pl *p, Atom *x, bool nonterminals, Name *module, Name *name,
                            unsigned *arity) {
    x = pl_swi(p) ? pl_unqualified(p, x, "atom", module) : pl_value(p, x);
    if (!x)
        return NULL;
    unsigned extra = nonterminals && pl_has(x, "//", 2) ? 2 : 0;
    if (!extra && !pl_has(x, "/", 2)) {
        pl_atom_type(p, "predicate_indicator", x);
        return NULL;
    }
    Atom *id = pl_part(p, x, 0), *n = pl_part(p, x, 1);
    if (id->kind != ATOM_SYMBOL) {
        pl_atom_type(p, "atom", id);
        return NULL;
    }
    int64_t count;
    if (!pl_int_argument(p, n, &count))
        return NULL;
    if (count < 0) {
        pl_atom_domain(p, "not_less_than_zero", n);
        return NULL;
    }
    if (count > PL_MAX_ARITY - extra) {
        pl_error(p, "representation_error", pl_swi(p) ? "max_procedure_arity" : "max_arity", NULL);
        return NULL;
    }
    *name = pl_symbol_spelling(p, atom_symbol_current_id(id));
    *arity = (unsigned)count + extra;
    return x;
}
/* In SWI-Prolog's profile modules and Name//Arity stand wherever Name/Arity does. */
Atom *pl_read_indicator(Pl *p, Atom *x, Name *module, Name *name, unsigned *arity) {
    return read_indicator(p, x, pl_swi(p), module, name, arity);
}
/* The entry of the module, which without CREATE can be an import. In ISO the
 * directives, which create one, also take Name//Arity (13211-3, 6.2.1.1). */
Pred *pl_indicated(Pl *p, Name module, Atom *x, bool create) {
    Name name;
    unsigned arity;
    if (!(x = read_indicator(p, x, pl_swi(p) || (create && !p->strict), &module, &name, &arity)))
        return NULL;
    if (!create && !pl_procedure_arity(p, arity))
        return NULL;
    if (pl_protected(p, name, arity)) {
        pl_atom_permission(p, "modify", "static_procedure", x);
        return NULL;
    }
    /* A declaration defines the predicate in its module. */
    return create ? pl_definition(p, module, name, arity) : pl_own_pred(p, module, name, arity);
}
/* '$redirect'(+Module:Name/Arity, -Old, +New): NEW is By-Names, or [] for a
 * predicate that nothing wraps. It stays whatever becomes of the clauses. */
bool pl_redirect(Pl *p, const PlCall *call) {
    Pred *pred = pl_indicated(p, NULL, call->args[0], true);
    if (!pred)
        return false;
    const PlWrapping *old = pred->wrapping;
    Atom *none = pl_atom_list(p, NULL, 0, NULL);
    if (!meet(p, call->args[1], old ? pl_term(p, "-", pl_symbol_atom(p, old->by->name),
                                              pl_own_image(p, old->names)) : none))
        return false;
    Atom *new = pl_value(p, call->args[2]);
    if (!pl_has(new, "-", 2)) {
        pl_unwrap(pred);
        return true;
    }
    Name by = pl_system_text(p, pl_part(p, new, 0), 0, "atom");
    if (!by)
        return false;
    Atom *names = pl_ordered_image(p, pl_part(p, new, 1));
    Pred *target = pl_pred_in(p, pred->module, intern(p, by), pred->arity, true);
    PlWrapping *w = malloc(sizeof(*w));
    if (!w)
        pl_exhausted();
    *w = (PlWrapping){.by = target};
    arena_init(&w->store);
    if (!(w->names = atom_deep_copy(&w->store, names))) {
        arena_free(&w->store);
        free(w);
        pl_exhausted();
    }
    pl_unwrap(pred);
    pred->wrapping = w;
    pl_enclose(pred);
    return true;
}
/* '$static'(+Indicator): from now on the predicate stays as it is. Its clauses
 * keep their references and their places. Without any it is undefined. */
bool pl_make_static(Pl *p, const PlCall *call) {
    Pred *pred = pl_effective_pred(pl_indicated(p, NULL, call->args[0], false));
    if (!pred)
        return false;
    const Link *l = pred->all.first;
    while (l && l->clause->died != UINT64_MAX)
        l = l->next;
    if (l)
        pred->dynamic = false;
    else
        pl_abolish(p, pred);
    return true;
}
/* '$watch'(+Channel, -Old, +New): is the program told of what happens to a
 * predicate, or of the event with this name? */
bool pl_watch(Pl *p, const PlCall *call) {
    const Atom *channel = pl_value(p, call->args[0]);
    bool on, always = true, *watched = &always;
    if (channel->kind != ATOM_SYMBOL) {
        Name module = NULL, name;
        unsigned arity;
        if (!pl_read_indicator(p, call->args[0], &module, &name, &arity))
            return false;
        watched = &pl_effective_pred(pl_pred_in(p, module, name, arity, true))->watched;
    } else if (pl_has(channel, "erase", 0))
        watched = &p->watches_records;
    if (!pl_switch(p, call->args[2], &on) ||
        !meet(p, call->args[1], pl_symbol_atom(p, *watched ? "true" : "false")))
        return false;
    *watched = on;
    return true;
}
Pred *pl_by_indicator(Pl *p, Term *x, bool create) {
    return pl_effective_pred(pl_indicated(p, NULL, pl_capture_term(p, x, p->heap), create));
}
Pred *pl_clause_access(Pl *p, Name module, Name name, unsigned arity, bool retract) {
    if (!retract && !pl_procedure_arity(p, arity))
        return NULL;
    /* Reading sees what a call in MODULE would run, inherited or not.
     * A removal only touches the module's own predicate. */
    Pred *pred = retract ? pl_pred_in(p, module, name, arity, false)
                         : pl_lookup_procedure(p, module, name, arity);
    /* ISO protects the syntax names even before any attempt to define
     * them. SWI allows a local definition of some private built-ins. */
    bool restricted = !(pred && pred->defined) &&
                      (retract || !pl_swi(p) ? pl_protected(p, name, arity)
                                              : pl_reserved(p, name, arity));
    if (restricted || (pred && (pred->protected || pred->system_link)) ||
        (pred && pred->defined && !pred->dynamic &&
         (retract || !pl_swi(p) || (p->protect_static_code && !pred->clausable)))) {
        pl_permission(p, retract ? "modify" : "access",
                      retract ? "static_procedure" : "private_procedure",
                      pred ? pl_owner_indicator(p, pred) : pl_indicator(p, name, arity));
        return NULL;
    }
    return pred;
}
static bool check_operator(Pl *p, int64_t priority, Name spec, Atom *x) {
    bool swi = pl_swi(p);
    if (x->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", x);
    if (pl_has(x, ",", 0))
        return pl_atom_permission(p, "modify", "operator", x);
    if ((!swi && (pl_has(x, "[]", 0) || pl_has(x, "{}", 0))) ||
        (pl_has(x, "|", 0) && (strlen(spec) != 3 || (priority > 0 && priority <= 1000))))
        return pl_atom_permission(p, "create", "operator", x);
    /* In ISO, a name is not both an infix and a postfix operator. */
    if (!swi && priority && spec[0] != 'f' &&
        pl_operator(p, NULL, pl_symbol_spelling(p, atom_symbol_current_id(x)), spec[2] ? PL_POSTFIX : PL_INFIX))
        return pl_atom_permission(p, "create", "operator", x);
    return true;
}
/* X without the modules before it, the last of which becomes MODULE. Anything else
 * before a colon stays, for the caller to refuse. */
Atom *pl_of_module(Pl *p, Atom *x, Name *module) {
    PlQualified q = pl_qualified(x);
    for (Atom *m; pl_swi(p) && (m = pl_next_module(p, &q));) {
        if (m->kind != ATOM_SYMBOL)
            return q.pair;
        *module = pl_module_name(p, m);
    }
    return pl_value(p, q.value);
}
/* The type of an operator, or NULL for a variable. */
bool pl_specifier(Pl *p, Atom *type, Name *spec) {
    const Atom *v = pl_scan_resolve(p, type);
    *spec = v->kind == ATOM_SYMBOL ? pl_symbol_spelling(p, atom_symbol_current_id(v)) : NULL;
    if (v->kind == ATOM_VAR || (*spec && pl_spec(*spec)))
        return true;
    return *spec || (pl_swi(p) && cetta_term_is_nil(v, p->lists))
               ? pl_atom_domain(p, "operator_specifier", type) : pl_atom_type(p, "atom", type);
}
/* The arguments are those of op(Priority, Type, Names). MODULE gets the operators,
 * unless the names have a module of their own. */
bool pl_define_operators(Pl *p, Name module, Atom *const *args) {
    Atom *priority = pl_value(p, args[0]), *type = pl_value(p, args[1]);
    Atom *names = pl_of_module(p, args[2], &module);
    int64_t height;
    if (type->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (type->kind != ATOM_SYMBOL && !(pl_swi(p) && cetta_term_is_nil(type, p->lists)))
        return pl_atom_type(p, "atom", type);
    if (!pl_int_argument(p, priority, &height))
        return false;
    /* A module can have what it inherits again, once it has something else. */
    if (height < (pl_swi(p) && module ? -1 : 0) || height > 1200)
        return pl_atom_domain(p, "operator_priority", priority);
    Name spec;
    if (!pl_specifier(p, type, &spec))
        return false;
    if (names->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (module == p->system)
        return pl_atom_permission(p, "redefine", "operator",
                                  pl_term(p, ":", pl_module_atom(p, module), names));
    if (names->kind == ATOM_SYMBOL) {
        if (!check_operator(p, height, spec, names))
            return false;
        if (module)
            pl_module(p, module);
        pl_op(p, module, (int)height, spec, pl_symbol_spelling(p, atom_symbol_current_id(names)));
        return true;
    }
    PlListWalk end = pl_walk_list(names);
    PlListPart part = pl_list_end(p, &end);
    if (part != PL_LIST_END)
        return part == PL_LIST_OPEN ? pl_instantiation(p)
                                    : pl_atom_type(p, "list", pl_swi(p) ? end.rest : names);
    /* All of them become operators, or none. */
    for (int defines = 0; defines < 2; ++defines) {
        PlListWalk walk = pl_walk_list(names);
        for (Atom *x; pl_next_item(p, &walk, &x) == PL_ITEM;) {
            x = pl_value(p, x);
            if (defines)
                pl_op(p, module, (int)height, spec, pl_symbol_spelling(p, atom_symbol_current_id(x)));
            else if (!check_operator(p, height, spec, x))
                return false;
        }
        if (module)
            pl_module(p, module);
    }
    return true;
}
/* One declaration supplies the spellings, signatures and permission
 * to inspect a resolved input in a fixed binding store. A permission
 * alone does not say which tags pass, or even that a tag suffices. */
typedef enum {
#define TERM_ID(key, id, name) id,
    CESTA_TABLE_Operations_ROWS(TERM_ID)
#undef TERM_ID
    TEST_NONE
} TypeTest;
static const char *const type_tests[TEST_NONE] = {
#define TERM_NAME(key, id, name) [id] = name,
    CESTA_TABLE_Operations_ROWS(TERM_NAME)
#undef TERM_NAME
};
#define TERM_EFFECT(id, effect) enum { id##_READS = (effect) == 1u };
CESTA_OPERATION_QUERY_EFFECT_ROWS(TERM_EFFECT)
#undef TERM_EFFECT
static const bool tag_candidates[TEST_NONE + 1] = {
#define TERM_CANDIDATE(id) [id] = id##_READS,
    CESTA_OPERATION_SPECULATIVE_FIELDS(TERM_CANDIDATE)
#undef TERM_CANDIDATE
};
static TypeTest type_test(Name name) {
    for (TypeTest i = 0; i < TEST_NONE; i++)
        if (*type_tests[i] == *name && !strcmp(type_tests[i], name))
            return i;
    return TEST_NONE;
}
bool pl_type_test_name(Name name) {
    return type_test(name) != TEST_NONE;
}
static int accepts(TypeTest test, Tag tag, bool compound) {
    compound |= tag == PL_NULLARY;
    switch (test) {
    case TEST_VAR: return tag == VARIABLE;
    case TEST_NONVAR: return tag != VARIABLE;
    case TEST_INTEGER: return tag == INTEGER || tag == PL_BIGINT;
    case TEST_FLOAT: return tag == REAL;
    case TEST_NUMBER: return pl_number(tag);
    case TEST_ATOM: return tag == FUNCTOR && !compound;
    case TEST_ATOMIC: return !compound && tag != VARIABLE;
    case TEST_COMPOUND: return compound;
    case TEST_CALLABLE: return tag == FUNCTOR || tag == PL_NULLARY;
    case TEST_GROUND:
    case TEST_ACYCLIC_TERM:
    case TEST_NONE: break;
    }
    return -1;
}
int pl_type_test(Name name, Tag tag, bool compound) {
    return accepts(type_test(name), tag, compound);
}
uint16_t pl_type_test_mask(Name name) {
    TypeTest test = type_test(name);
    uint16_t mask = 0;
    if (tag_candidates[test])
        for (Tag tag = VARIABLE; tag <= PL_NULLARY; ++tag) {
            int holds = accepts(test, tag, tag == PL_NULLARY);
            if (holds < 0)
                return 0;
            if (holds)
                mask |= (uint16_t)(1u << tag);
        }
    return mask;
}

/* The built-ins that read an image of their call. All others work on the
 * shared store: see selection.c and term_ops.c. */
bool pl_builtin(Pl *p, Goal *g, bool *found) {
    Term *t = deref(g->term);
    *found = true;
    if (pl_arity(t) == 1 && pl_assertion(p, pl_name(t), 1))
        return pl_add(p, arg(t, 0), !strcmp(pl_name(t), "asserta"), PL_ASSERT);
    return pl_io(p, g, found);
}
