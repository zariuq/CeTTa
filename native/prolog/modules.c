#include "activation.h"

/* A predicate names its module itself. A record keeps what else is known of
 * a module: its class, where its text is, the operators that it exports, and
 * the modules whose definitions it inherits where it has none of its own. The
 * first goal or predicate that names a module makes its record. Until then a
 * module is one that the program could have, and inherits from user.
 * user, the modules of the libraries, and those without a text whose name
 * begins with a dollar sign inherit only the built-ins. */
typedef struct PlExported {
    struct PlExported *next;
    Atom *operator; /* as the text has it */
} Exported;
struct PlModule {
    struct PlModule *next;
    Name name; /* NULL for user, as in a predicate */
    Name class, file;
    unsigned line;
    bool library; /* its text is in CeTTa's library directory */
    Exported *operators;
    struct {
        const Name *items;
        size_t count;
    } bases;
    PlSyntax syntax;
    Name unknown;  /* the flag of this name, or NULL: what its bases have */
    size_t limit;  /* of the space for its clauses, or 0 */
    size_t filled; /* at least so much of it is used */
    PlModuleWatch *watch;
};
static const char *const classes[] = {"user",        "system", "library", "test",
                                      "development", "temporary"};

static bool systems(const Pl *p, Name module) {
    return module == p->system || (module && *module == '$');
}
static PlModule *known(const Pl *p, Name name) {
    PlModule **m = name ? pl_module_of(p, name) : NULL;
    return m ? *m : name ? NULL : p->user_module;
}
static void set_bases(Pl *p, PlModule *m, const Name *names, size_t n) {
    Name *items = pl_raw(&p->db, (n + 1) * sizeof(*items));
    for (size_t i = 0; i < n; i++)
        items[i] = names[i];
    m->bases.items = items;
    m->bases.count = n;
    if (!m->name && (n != 1 || names[0] != p->system))
        p->user_inherits = true;
    ++p->definitions;
}
/* What MODULE inherits from. As long as nothing else is said, that is system
 * for user, user for a module of the program, and nothing for system. */
size_t pl_bases(const Pl *p, Name module, const Name **items) {
    static const Name user = NULL;
    const PlModule *m = module || p->user_inherits ? known(p, module) : NULL;
    if (m) {
        *items = m->bases.items;
        return m->bases.count;
    }
    *items = module && !systems(p, module) ? &user : &p->system;
    return module != p->system;
}
/* The flag unknown says what becomes of a call to a predicate that is not there. A
 * module that has not set it has what the first of its bases says. */
Name pl_unknown_flag(const Pl *p, Name module) {
    const PlModule *m;
    const Name *items;
    while (!((m = known(p, module)) && m->unknown)) {
        if (!pl_bases(p, module, &items))
            return "error";
        module = *items;
    }
    return m->unknown;
}
void pl_set_unknown_flag(Pl *p, Name module, Name value) {
    pl_module(p, module)->unknown = value;
}
size_t pl_module_count(const Pl *p) {
    size_t n = 0;
    for (const PlModule *m = p->modules; m; m = m->next)
        ++n;
    return n;
}
PlModule *pl_module(Pl *p, Name name) {
    PlModule *m = known(p, name);
    if (m)
        return m;
    if (name != p->system)
        pl_module(p, p->system);
    const Name *items;
    size_t count = pl_bases(p, name, &items);
    m = pl_alloc(&p->db, sizeof(*m));
    *m = (PlModule){.name = name, .class = systems(p, name) ? "system" : "user",
                    .syntax = pl_plain_syntax(p)};
    set_bases(p, m, items, count);
    if (name)
        pl_name_symbol(p, name);
    PlModule **at = name ? pl_module_of(p, name) : &p->user_module;
    if (!at)
        pl_exhausted();
    m->next = p->modules;
    return *at = p->modules = m;
}

PlModuleWatch *pl_module_watch(Pl *p, Name name, bool create) {
    PlModule *m = create ? pl_module(p, name) : known(p, name);
    if (m && !m->watch && create) {
        m->watch = pl_alloc(&p->db, sizeof(*m->watch));
        m->watch->module = m->name ? m->name : "user";
    }
    return m ? m->watch : NULL;
}

/* Notifications need no storage on the publication path. A direction
 * stamp survives compaction of the clauses, including the last one. */
void pl_module_changed(Pl *p, Pred *pred, uint64_t generation, bool added) {
    PlModuleWatch *watch = pl_module_watch(p, pred->module, false);
    if (!watch)
        return;
    if (added)
        pred->added_at = generation;
    else
        pred->removed_at = generation;
    watch->changed = generation;
    pl_work_notify(&watch->readers);
}
/* Syntax is visible through a module even when a different query
 * changes it. A reader takes a copy at the start of each sentence. */
PlSyntax *pl_module_syntax(Pl *p, Name name) {
    return name && pl_swi(p) ? &pl_module(p, name)->syntax : &p->user_syntax;
}
PlSyntax pl_read_syntax(Pl *p, Name name) {
    PlSyntax syntax = *pl_module_syntax(p, name);
    syntax.unicode_atoms = p->unicode_atoms;
    return syntax;
}
static void exports_nothing(Pl *p, PlModule *m) {
    m->operators = NULL;
    for (Pred *pred = p->predicates.first; pred; pred = pred->later)
        pred->exported &= pred->module != m->name;
}
/* The text of a module begins. It says what the module exports from now on. */
void pl_module_text(Pl *p, Name name, Name file, unsigned line, bool library) {
    bool present = pl_module_exists(p, name);
    PlModule *m = pl_module(p, name);
    m->file = file;
    m->line = line;
    if (present)
        exports_nothing(p, m);
    if (library && !m->library) {
        m->library = true;
        m->class = strncmp(name, "system_", 7) && *name != '$' ? "library" : "system";
        set_bases(p, m, &p->system, 1);
    } else if (!library && *name == '$') {
        static const Name user = NULL;
        m->class = "user";
        set_bases(p, m, &user, 1);
    }
}
/* The text that made the module is gone. */
void pl_module_unloaded(Pl *p, Name name) {
    PlModule *m = pl_module(p, name);
    if (name && name == p->normalizer_module) {
        p->normalize_hook = false;
        p->normalizer_module = NULL;
    }
    m->file = NULL;
    exports_nothing(p, m);
}
/* '$empty_module'(+Module): the module has what a new one has, and the predicates
 * that belong to a thread. Who imported others from it keeps the import. */
bool pl_empty_module(Pl *p, const PlCall *call) {
    static const Name user = NULL;
    PlModule *m = pl_module(p, pl_module_name(p, pl_value(p, call->args[0])));
    pl_module_unloaded(p, m->name);
    m->library = false;
    if (strcmp(m->class, "temporary"))
        m->class = systems(p, m->name) ? "system" : "user";
    m->bases.items = systems(p, m->name) ? &p->system : &user;
    m->bases.count = 1;
    m->unknown = NULL;
    m->syntax = pl_plain_syntax(p);
    for (Operator *op = p->ops; op; op = op->next)
        if (op->module == m->name)
            op->priority = -1;
    for (Pred *pred = p->predicates.first; pred; pred = pred->later) {
        if (pred->module != m->name)
            continue;
        if (pred->imported) {
            pl_drop_import(p, pred);
        } else if (!(pred->marks & PL_THREAD_LOCAL))
            pl_abolish(p, pred);
    }
    return true;
}
void pl_export_operator(Pl *p, Name module, Atom *operator) {
    Exported *e = pl_raw(&p->db, sizeof(*e)), **end = &pl_module(p, module)->operators;
    *e = (Exported){.operator = atom_deep_copy(&p->db, operator)};
    if (!e->operator)
        pl_exhausted();
    while (*end)
        end = &(*end)->next;
    *end = e;
}
void pl_module_class(Pl *p, Name name, Name class) {
    pl_module(p, name)->class = class;
}
bool pl_library_module(const Pl *p, Name module) {
    const PlModule *m = known(p, module);
    return m && m->library;
}
/* A library that defines built-ins. */
bool pl_system_module(const Pl *p, Name module) {
    const PlModule *m = known(p, module);
    return m && m->library && !strcmp(m->class, "system");
}
/* Whether MODULE is one of these, or the module of the built-ins itself. */
bool pl_is_system(const Pl *p, Name module) {
    return module == p->system || pl_system_module(p, module);
}
static bool selects(Pl *p, Atom *selection, const Atom *operator) {
    PlListWalk walk = pl_walk_list(selection);
    for (Atom *x; pl_next_item(p, &walk, &x) == PL_ITEM;) {
        x = pl_value(p, x);
        bool same = pl_has(x, "op", 3);
        for (unsigned i = 0; same && i < 3; ++i) {
            Atom *pattern = pl_part(p, x, i);
            same = pattern->kind == ATOM_VAR || atom_eq(operator->expr.elems[i + 1], pattern);
        }
        if (same)
            return true;
    }
    return false;
}
/* INTO gets the operators that MODULE exports, and if AGAIN exports them itself. A
 * list selects them, or with EXCEPT those that stay out. */
bool pl_share_operators(Pl *p, Name into, Name module, Atom *selection, bool except, bool again) {
    const PlModule *from = known(p, module);
    for (const Exported *e = from ? from->operators : NULL; e; e = e->next) {
        if (selection && selects(p, selection, e->operator) == except)
            continue;
        if (!pl_define_operators(p, into, e->operator->expr.elems + 1))
            return false;
        if (again)
            pl_export_operator(p, into, e->operator);
    }
    return true;
}
static const Operator *inherited(const Pl *p, const Operator *all, Name module, int kind) {
    for (const Operator *op = all; op; op = op->other)
        if (op->module == module && op->kind == kind && op->priority >= 0)
            return op;
    const Name *items;
    const Operator *op = NULL;
    for (size_t i = 0, n = pl_bases(p, module, &items); !op && i < n; i++)
        op = inherited(p, all, items[i], kind);
    return op;
}
const Operator *pl_operator(const Pl *p, Name module, Name name, int kind) {
    Operator **all = pl_operators_of(p, name);
    const Operator *op = all ? *all : NULL;
    while (op && op->kind != kind)
        op = op->other;
    op = op ? inherited(p, op, module, kind) : NULL;
    return op && op->priority ? op : NULL;
}
bool pl_is_operator(const Pl *p, Name module, Name name) {
    return pl_operator(p, module, name, PL_INFIX) || pl_operator(p, module, name, PL_PREFIX) ||
           pl_operator(p, module, name, PL_POSTFIX);
}

/* A module that defines no such predicate gets the definition of the first of its
 * bases that has or gets one. If a goal of a clause or of a control construct BINDS
 * the name, the module keeps what is found as if it had imported it, and so do the
 * bases on the way there. Such a goal does not see what user has in place of a
 * predicate at the core of the system. */
static bool in_core(Pl *p, Name name, unsigned arity) {
    return p->redefines && pl_fixed_name(p, name, arity);
}
static Pred *found_in_bases(Pl *p, Name module, Name name, unsigned arity, bool binds) {
    const Name *items;
    size_t n = module || p->user_inherits ? pl_bases(p, module, &items) : 0;
    for (size_t i = 0; i < n; i++) {
        bool hidden = binds && !items[i] && in_core(p, name, arity);
        Pred *pred = hidden ? NULL : pl_pred_in(p, items[i], name, arity, false);
        if (!pl_settles(pred) && !(pred = found_in_bases(p, items[i], name, arity, binds)))
            continue;
        Pred *entry = binds && pred->defined ? pl_pred_in(p, module, name, arity, true) : NULL;
        if (entry && !entry->imported && !entry->apart) {
            entry->imported = pred;
            pl_define(p, entry);
            entry->weak = false;
        }
        return pred;
    }
    return NULL;
}
/* What the module of ENTRY has under its name. An import that nobody defines is sought
 * from the module on that should have it, and from there only in bases, which form no
 * cycle. If nobody defines it at all, the entry of the undefined predicate answers. */
Pred *pl_sought_procedure(Pl *p, Pred *entry, bool binds) {
    Pred *pred = pl_effective_pred(entry);
    if (pl_settles(pred) || pred->system_link || (binds && pred->local_name) ||
        entry->missed == p->definitions)
        return pred;
    binds &= !entry->apart;
    Pred *found = found_in_bases(p, pred->module, pred->name, pred->arity, binds);
    if (!found && !(binds && in_core(p, pred->name, pred->arity)))
        entry->missed = p->definitions;
    return found ? found : pred;
}
static Pred *procedure(Pl *p, Name module, Name name, unsigned arity, bool binds) {
    Pred *entry = pl_own_pred(p, module, name, arity);
    return entry ? pl_sought_procedure(p, entry, binds) : found_in_bases(p, module, name, arity, binds);
}
/* A module's own definitions and imports precede inheritance. A library
 * module does not inherit the application's overrides of built-ins. */
Pred *pl_lookup_procedure(Pl *p, Name module, Name name, unsigned arity) {
    return procedure(p, module, name, arity, false);
}
Pred *pl_bound_procedure(Pl *p, Name module, Name name, unsigned arity) {
    return procedure(p, module, name, arity, true);
}
bool pl_among(const PlModules *all, Name module) {
    for (size_t i = 0; i < all->count; i++)
        if (all->items[i] == module)
            return true;
    return false;
}
/* Adds MODULE and the modules that it inherits from, each once, in the order
 * in which a definition is sought. */
void pl_modules_in_view(Pl *p, Name module, PlModules *all) {
    if (pl_among(all, module))
        return;
    PUSH_TEMP(all->items, all->count, all->room, module);
    const Name *items;
    for (size_t i = 0, n = pl_bases(p, module, &items); i < n; i++)
        pl_modules_in_view(p, items[i], all);
}
bool pl_inherits(const Pl *p, Name module, Name from) {
    if (module == from)
        return true;
    const Name *items;
    for (size_t i = 0, n = pl_bases(p, module, &items); i < n; i++)
        if (pl_inherits(p, items[i], from))
            return true;
    return false;
}

/* A local declaration owns a slot in the module's name table even
 * after abolish/1 clears its definition. A later definition reuses
 * that slot. Only the live clauses contribute their bodies. */
static size_t program_size(const Pl *p, Name module) {
    size_t bytes = 0;
    for (const Pred *pred = p->predicates.first; pred; pred = pred->later) {
        if (pred->module != module || pred->imported)
            continue;
        bytes += sizeof(*pred);
        for (const Link *l = pred->all.first; l; l = l->next)
            if (l->clause->died == UINT64_MAX)
                bytes += sizeof(*l) + sizeof(*l->clause) + l->clause->bytes;
    }
    return bytes;
}
static bool within(Pl *p, PlModule *m, size_t more) {
    if (m->filled + more > m->limit)
        m->filled = program_size(p, m->name);
    m->filled += more;
    return m->filled <= m->limit;
}
/* Whether the limit of its module leaves room for a clause of PRED whose terms
 * take so many BYTES. Clauses that were erased are counted only when the space
 * seems to be used up. */
bool pl_program_space(Pl *p, const Pred *pred, size_t bytes) {
    PlModule *m = known(p, pred->module);
    bytes += sizeof(Link) + sizeof(Clause);
    if (!m || !m->limit || within(p, m, bytes))
        return true;
    m->filled -= bytes;
    return pl_error(p, "resource_error", "program_space", NULL);
}

/* The name of a module, NULL for user. */
static bool module_name(Pl *p, const Atom *x, Name *name) {
    Atom *module = pl_value(p, x);
    if (module->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", module);
    *name = pl_module_name(p, module);
    return true;
}
bool pl_module_exists(const Pl *p, Name name) {
    return !name || name == p->system || known(p, name);
}

bool pl_current_module(Pl *p, const PlCall *call) {
    Atom *x = pl_value(p, call->args[0]);
    if (x->kind != ATOM_VAR)
        return x->kind == ATOM_SYMBOL && pl_module_exists(p, pl_module_name(p, x));
    PlAnswers found = {0};
    pl_module(p, NULL);
    for (const PlModule *m = p->modules; m; m = m->next)
        pl_answer(p, call, &found, pl_module_atom(p, m->name), NULL, NULL);
    return pl_answers(p, call, &found);
}

enum {
    CLASS, TEXT_FILE, TEXT_LINE, EXPORTS, EXPORTED_OPERATORS, SIZE, PROGRAM_SIZE, PROGRAM_SPACE,
    GENERATION, MODULE_PROPERTIES
};
static const char *const properties[MODULE_PROPERTIES] = {
    [CLASS] = "class", [TEXT_FILE] = "file", [TEXT_LINE] = "line_count", [EXPORTS] = "exports",
    [EXPORTED_OPERATORS] = "exported_operators", [SIZE] = "size",
    [PROGRAM_SIZE] = "program_size", [PROGRAM_SPACE] = "program_space",
    [GENERATION] = "last_modified_generation"};
static Atom *exports(Pl *p, const PlModule *m, bool operators) {
    Atom **items = NULL;
    size_t n = 0, room = 0;
    if (operators)
        for (const Exported *e = m->operators; e; e = e->next)
            PUSH_TEMP(items, n, room, pl_own_image(p, e->operator));
    else
        for (const Pred *pred = p->predicates.first; pred; pred = pred->later)
            if (pred->module == m->name && pred->exported)
                PUSH_TEMP(items, n, room, pl_indicator_atom(p, pred->name, pred->arity));
    Atom *list = pl_atom_list(p, items, n, NULL);
    pl_drop(items);
    return list;
}
static Atom *module_property(Pl *p, const PlModule *m, unsigned i) {
    Atom *value = NULL;
    switch (i) {
    case CLASS: value = pl_symbol_atom(p, m->class); break;
    case TEXT_FILE: value = m->file ? pl_symbol_atom(p, m->file) : NULL; break;
    case TEXT_LINE: value = m->file ? pl_integer_atom(p, m->line) : NULL; break;
    case EXPORTS:
    case EXPORTED_OPERATORS: value = exports(p, m, i == EXPORTED_OPERATORS); break;
    case SIZE:
    case PROGRAM_SIZE: {
        size_t bytes = program_size(p, m->name);
        value = pl_integer_atom(p, (int64_t)(bytes + (i == SIZE ? sizeof(*m) : 0)));
        break;
    }
    case PROGRAM_SPACE: value = m->limit ? pl_integer_atom(p, (int64_t)m->limit) : NULL; break;
    case GENERATION: {
        uint64_t last = 0;
        for (const Pred *pred = p->predicates.first; pred; pred = pred->later)
            if (pred->module == m->name && !pred->imported && pred->revision > last)
                last = pred->revision;
        value = pl_integer_atom(p, (int64_t)last);
        break;
    }
    }
    return value ? pl_term(p, properties[i], value) : NULL;
}
bool pl_module_property(Pl *p, const PlCall *call) {
    Atom *module = pl_value(p, call->args[0]), *property = pl_value(p, call->args[1]);
    unsigned first = 0, end = MODULE_PROPERTIES;
    if (property->kind != ATOM_VAR) {
        while (first < end && !pl_has(property, properties[first], 1))
            first++;
        end = first < end ? first + 1 : 0;
    }
    bool each = module->kind == ATOM_VAR;
    if (first >= end)
        return false;
    if (!each && module->kind != ATOM_SYMBOL)
        return end - first == 1 && pl_atom_type(p, "atom", module);
    Name name = each ? NULL : pl_module_name(p, module);
    if (!each && !pl_module_exists(p, name))
        return false;
    PlAnswers found = {0};
    const PlModule *first_one = pl_module(p, name);
    for (const PlModule *m = each ? p->modules : first_one; m; m = each ? m->next : NULL)
        for (unsigned i = first; i < end; i++) {
            Atom *value = module_property(p, m, i);
            if (value)
                pl_answer(p, call, &found, pl_module_atom(p, m->name), value, NULL);
        }
    return pl_answers(p, call, &found);
}
static bool would_cycle(Pl *p, Name module, Name base) {
    return pl_inherits(p, base, module) &&
           !pl_atom_permission(p, "add_import", "module", pl_module_atom(p, module));
}
bool pl_set_module(Pl *p, const PlCall *call) {
    Name module = NULL, base = NULL;
    Atom *property = pl_unqualified(p, call->args[0], "atom", &module);
    if (!property)
        return false;
    unsigned arity = 0;
    if (!pl_called(p, property, &arity) || arity != 1)
        return pl_atom_type(p, "module_property", property);
    Atom *value = pl_part(p, property, 0);
    bool class = pl_has(property, "class", 1), space = pl_has(property, "program_space", 1);
    if (pl_has(property, "$text", 1) && pl_has(value, ":", 2)) {
        Atom *file = pl_part(p, value, 0), *line = pl_part(p, value, 1);
        if (file->kind != ATOM_SYMBOL)
            return pl_atom_type(p, "atom", file);
        if (!pl_is_int64(line))
            return pl_atom_type(p, "integer", line);
        PlModule *m = pl_module(p, module);
        m->file = pl_symbol_spelling(p, atom_symbol_current_id(file));
        m->line = line->ground.ival;
        return true;
    }
    if (!class && !space && !pl_has(property, "base", 1))
        return pl_atom_domain(p, "module_property", property);
    if (space) {
        if (!pl_is_int64(value))
            return pl_atom_type(p, "integer", value);
        if (value->ground.ival < 0)
            return pl_atom_domain(p, "not_less_than_zero", value);
        size_t limit = (size_t)value->ground.ival, used = program_size(p, module);
        if (limit && used > limit)
            return pl_atom_permission(p, "limit", "program_space", pl_module_atom(p, module));
        PlModule *m = pl_module(p, module);
        m->limit = limit;
        m->filled = used;
        p->limits_programs |= limit != 0;
        return true;
    }
    if (value->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", value);
    if (class) {
        for (size_t i = 0; i < sizeof(classes) / sizeof(*classes); i++)
            if (pl_has(value, classes[i], 0)) {
                pl_module(p, module)->class = classes[i];
                return true;
            }
        return pl_atom_domain(p, "module_class", value);
    }
    base = pl_module_name(p, value);
    if (would_cycle(p, module, base))
        return false;
    pl_module(p, base);
    set_bases(p, pl_module(p, module), &base, 1);
    return true;
}

bool pl_import_modules(Pl *p, const PlCall *call) {
    Name module = NULL;
    if (!module_name(p, call->args[0], &module))
        return false;
    const PlModule *m = pl_module(p, module);
    PlAnswers found = {0};
    for (size_t i = 0; i < m->bases.count; i++)
        pl_answer(p, call, &found, NULL, pl_module_atom(p, m->bases.items[i]), NULL);
    return pl_answers(p, call, &found);
}
bool pl_add_import_module(Pl *p, const PlCall *call) {
    Name module = NULL, base = NULL;
    if (!module_name(p, call->args[0], &module) || !module_name(p, call->args[1], &base))
        return false;
    Atom *where = pl_value(p, call->args[2]);
    if (where->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", where);
    if (would_cycle(p, module, base))
        return false;
    PlModule *m = pl_module(p, module);
    size_t n = m->bases.count;
    for (size_t i = 0; i < n; i++)
        if (m->bases.items[i] == base)
            return true;
    pl_module(p, base);
    Name *names = pl_raw(&p->scratch, (n + 1) * sizeof(*names));
    bool first = pl_has(where, "start", 0);
    names[first ? 0 : n] = base;
    for (size_t i = 0; i < n; i++)
        names[i + first] = m->bases.items[i];
    set_bases(p, m, names, n + 1);
    return true;
}
bool pl_delete_import_module(Pl *p, const PlCall *call) {
    Name module = NULL, base = NULL;
    if (!module_name(p, call->args[0], &module) || !module_name(p, call->args[1], &base))
        return false;
    PlModule *m = pl_module(p, module);
    size_t n = m->bases.count, kept = 0;
    Name *names = pl_raw(&p->scratch, (n + 1) * sizeof(*names));
    for (size_t i = 0; i < n; i++)
        if (m->bases.items[i] != base)
            names[kept++] = m->bases.items[i];
    if (kept == n)
        return false;
    set_bases(p, m, names, kept);
    return true;
}

/* A built-in that no program can replace is there in every module. Nothing is
 * to be done for it. */
bool pl_export_predicate(Pl *p, Name module, Atom *indicator) {
    Name name;
    unsigned arity;
    if (!pl_read_indicator(p, indicator, &module, &name, &arity))
        return false;
    if (!pl_protected(p, name, arity))
        pl_pred_in(p, module, name, arity, true)->exported = true;
    return true;
}
/* X is an indicator or a term that calls the predicate. If MODULE does not export
 * that, and INTO has no import with its name, the program is TOLD about this one. */
static bool import_predicate(Pl *p, Name into, Name module, Atom *x, Atom **told) {
    unsigned arity = 0;
    Name name = pl_has(x, "/", 2) || pl_has(x, "//", 2) ? NULL : pl_called(p, x, &arity);
    if (!name && !pl_read_indicator(p, x, &module, &name, &arity))
        return false;
    if (module == into || pl_protected(p, name, arity))
        return true;
    Pred *pred = pl_pred_in(p, module, name, arity, true), *before = pl_own_pred(p, into, name, arity);
    if (before && pl_effective_pred(before) == pl_effective_pred(pred)) {
        before->weak = false;
        return true;
    }
    bool tell = !pred->exported && !(before && before->imported);
    if (!pred->defined) {
        Pred *seen = pl_lookup_procedure(p, module, name, arity);
        pred = seen && seen->defined ? seen : pred;
    }
    if (!pl_import_predicate(p, into, module, pred, name, true))
        return false;
    if (tell) {
        const Pred *is = pl_effective_pred(pred);
        Atom *what = pl_indicator_atom(p, is->name, is->arity);
        if (is->module)
            what = pl_term(p, ":", pl_module_atom(p, is->module), what);
        what = pl_term(p, "print_message", pl_symbol_atom(p, "warning"),
                       pl_term(p, "import_private", pl_module_atom(p, into), what));
        *told = *told ? pl_term(p, ",", *told, what) : what;
    }
    return true;
}
bool pl_export(Pl *p, const PlCall *call) {
    Name module = NULL;
    Atom *x = pl_unqualified(p, call->args[0], "atom", &module);
    if (!x)
        return false;
    if (!pl_has(x, ",", 2))
        return pl_export_predicate(p, module, x);
    PlDeclared *open = pl_declared(p, x, module);
    for (; pl_next_declared(p, &open); open = open->next)
        if (!pl_export_predicate(p, open->module, open->part))
            return false;
    return !p->error;
}
bool pl_import(Pl *p, const PlCall *call) {
    Atom *told = NULL;
    PlDeclared *open = pl_declared(p, call->args[0], call->module);
    for (; pl_next_declared(p, &open); open = open->next)
        if (!import_predicate(p, call->module, open->module, open->part, &told))
            return false;
    return !p->error && (!told || pl_replace_call(p, call, told));
}

bool pl_context_module(Pl *p, const PlCall *call) {
    return meet(p, call->args[0], pl_module_atom(p, call->module));
}
bool pl_source_modules(Pl *p, const PlCall *call) {
    unsigned variant = call->signature->variant, last = call->signature->arity - 1;
    bool typein = variant & PL_TYPEIN;
    Name current = typein ? p->typein : pl_source_module(p), name;
    if ((last || !(variant & PL_NEW_MODULE)) &&
        !meet(p, call->args[0], pl_module_atom(p, current)))
        return false;
    if (!(variant & PL_NEW_MODULE))
        return true;
    if (!module_name(p, call->args[last], &name))
        return false;
    bool known = pl_module_exists(p, name);
    if (typein)
        p->typein = name;
    else
        pl_set_source_module(p, name);
    pl_module(p, name);
    return known || !typein ||
           pl_replace_call(p, call, pl_term(p, "print_message", pl_symbol_atom(p, "warning"),
                                            pl_term(p, "no_current_module", pl_module_atom(p, name))));
}
