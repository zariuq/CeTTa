#include "internal.h"

/* A predicate names its module itself. A record keeps what else is known of
 * a module: its class, where its text is, the operators that it exports, and
 * the modules whose definitions it inherits where it has none of its own. A
 * module without a record is one of the program's and inherits from user.
 * user and the modules of the libraries inherit only the built-ins. */
struct PlModule {
    struct PlModule *next;
    Name name; /* NULL for user, as in a predicate */
    Name class, file;
    unsigned line;
    bool library; /* its text is in CeTTa's library directory */
    Term *operators;
    struct {
        Name *items;
        size_t count;
    } bases;
    size_t limit;  /* of the space for its clauses, or 0 */
    size_t filled; /* at least so much of it is used */
};
static const char *const classes[] = {"user",        "system", "library", "test",
                                      "development", "temporary"};

static PlModule *known(const Pl *p, Name name) {
    PlModule *m = p->modules;
    while (m && m->name != name)
        m = m->next;
    return m;
}
static void set_bases(Pl *p, PlModule *m, const Name *names, size_t n) {
    Name *items = pl_raw(&p->db, (n + 1) * sizeof(*items));
    for (size_t i = 0; i < n; i++)
        items[i] = names[i];
    m->bases.items = items;
    m->bases.count = n;
    if (!m->name)
        p->user_inherits = n > 1 || (n == 1 && strcmp(names[0], "system"));
}
PlModule *pl_module(Pl *p, Name name) {
    PlModule *m = known(p, name);
    if (m)
        return m;
    Name system = intern(p, "system"), base = name ? NULL : system;
    if (name != system)
        pl_module(p, system); /* which inherits nothing */
    m = pl_alloc(&p->db, sizeof(*m));
    *m = (PlModule){.name = name, .class = name == system ? "system" : "user"};
    set_bases(p, m, &base, name != system);
    m->next = p->modules;
    p->modules = m;
    return m;
}
/* The text of a module begins. */
void pl_module_text(Pl *p, Name name, Name file, unsigned line, bool library, Term *exports) {
    PlModule *m = pl_module(p, name);
    m->file = file;
    m->line = line;
    m->operators = NULL;
    if (library && !m->library) {
        Name system = intern(p, "system");
        m->library = true;
        m->class = strncmp(name, "system_", 7) && *name != '$' ? "library" : "system";
        set_bases(p, m, &system, 1);
    }
    Term *operators = nil(p);
    for (; exports && pl_is_cell(p, exports); exports = arg(exports, 1))
        if (has(arg(exports, 0), "op", 3))
            operators = cons(p, arg(exports, 0), operators);
    m->operators = pl_copy(p, &p->db, operators, false);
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
static bool same_operator(Term *op, Term *pattern) {
    for (unsigned i = 0; i < 3; i++) {
        Term *x = arg(op, i), *y = arg(pattern, i);
        if (pl_tag(y) != VARIABLE && (pl_tag(x) != pl_tag(y) || (pl_tag(x) == INTEGER
                                                                     ? pl_i64(x) != pl_i64(y)
                                                                     : pl_name(x) != pl_name(y))))
            return false;
    }
    return true;
}
/* INTO exports the operators of MODULE again, of a list only those that it
 * names. */
void pl_share_operators(Pl *p, Name into, Name module, Term *selection) {
    const PlModule *from = known(p, module);
    PlModule *to = pl_module(p, into);
    if (!from || !from->operators)
        return;
    bool some = selection && (pl_is_cell(p, selection) || pl_is_nil(p, selection));
    Term *all = to->operators ? to->operators : nil(p);
    for (Term *l = from->operators; pl_is_cell(p, l); l = arg(l, 1)) {
        bool wanted = !some;
        for (Term *s = selection; some && !wanted && pl_is_cell(p, s); s = arg(s, 1))
            wanted = has(arg(s, 0), "op", 3) && same_operator(arg(l, 0), arg(s, 0));
        if (wanted)
            all = cons(p, arg(l, 0), all);
    }
    to->operators = pl_copy(p, &p->db, all, false);
}

/* A module that defines no such predicate gets the definition of the first
 * of its bases that has or gets one. Otherwise the entry of an undefined
 * procedure answers, if there is one. */
Pred *pl_inherited(Pl *p, Name module, Name name, unsigned arity, Pred *own) {
    const PlModule *m = known(p, module);
    if (!m)
        return module && strcmp(module, "system") ? pl_pred(p, name, arity, false) : own;
    for (size_t i = 0; i < m->bases.count; i++) {
        Name base = m->bases.items[i];
        Pred *pred = pl_pred_in(p, base, name, arity, false);
        if (!pred || !pred->defined)
            pred = pl_inherited(p, base, name, arity, pred);
        if (pred && pred->defined)
            return pred;
        own = own ? own : pred;
    }
    return own;
}
static bool inherits(const Pl *p, Name module, Name from) {
    if (module == from)
        return true;
    const PlModule *m = known(p, module);
    if (!m)
        return module && !from;
    for (size_t i = 0; i < m->bases.count; i++)
        if (inherits(p, m->bases.items[i], from))
            return true;
    return false;
}

/* The space of a module's program: its predicates and their clauses. */
static size_t program_size(const Pl *p, Name module) {
    size_t bytes = 0;
    for (size_t b = 0; b < PL_PRED_BUCKETS; b++)
        for (const Pred *pred = p->preds[b]; pred; pred = pred->next) {
            if (pred->module != module || pred->imported || !pred->defined)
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
/* Whether the limit of its module leaves room for a clause of PRED. Clauses
 * that were erased are counted only when the space seems to be used up. */
bool pl_program_space(Pl *p, const Pred *pred, Term *clause) {
    PlModule *m = known(p, pred->module);
    size_t bytes = sizeof(Link) + sizeof(Clause) + pl_term_size(p, clause) * sizeof(Term *);
    if (!m || !m->limit || within(p, m, bytes))
        return true;
    m->filled -= bytes;
    return pl_error(p, "resource_error", "program_space", NULL);
}

/* The name of a module, NULL for user. */
static bool module_name(Pl *p, Term *t, Name *name) {
    if (pl_tag(t) == VARIABLE)
        return pl_instantiation(p);
    if (!is_atom(t))
        return pl_type(p, "atom", t);
    *name = has(t, "user", 0) ? NULL : pl_name(t);
    return true;
}
static Term *module_term(Pl *p, Name name) {
    return atom(p, name ? name : "user");
}
typedef struct {
    Name *items;
    size_t count, capacity;
} Names;
static void add_name(Pl *p, Names *names, Name name) {
    if (names->count == names->capacity) {
        size_t capacity = names->capacity ? 2 * names->capacity : 64;
        Name *items = pl_raw(p->heap, capacity * sizeof(*items));
        for (size_t i = 0; i < names->count; i++)
            items[i] = names->items[i];
        names->items = items;
        names->capacity = capacity;
    }
    names->items[names->count++] = name;
}
/* The modules there are: those with a record and those with a predicate. */
static Names all_modules(Pl *p) {
    Names names = {0};
    PlMap seen = {0};
    pl_module(p, NULL);
    pl_module(p, intern(p, "system"));
    for (const PlModule *m = p->modules; m; m = m->next) {
        add_name(p, &names, m->name);
        if (m->name)
            pl_remember(p, &seen, m->name, p);
    }
    for (size_t b = 0; b < PL_PRED_BUCKETS; b++)
        for (const Pred *pred = p->preds[b]; pred; pred = pred->next)
            if (pred->module && pred->defined && !pl_lookup(&seen, pred->module)) {
                pl_remember(p, &seen, pred->module, p);
                add_name(p, &names, pred->module);
            }
    return names;
}
static bool exists(const Pl *p, Name name) {
    if (!name || !strcmp(name, "system") || known(p, name))
        return true;
    for (size_t b = 0; b < PL_PRED_BUCKETS; b++)
        for (const Pred *pred = p->preds[b]; pred; pred = pred->next)
            if (pred->module == name && pred->defined)
                return true;
    return false;
}

bool pl_current_module(Pl *p, Goal *g, Term *t) {
    Term *x = arg(t, 0);
    if (pl_tag(x) != VARIABLE)
        return is_atom(x) && exists(p, has(x, "user", 0) ? NULL : pl_name(x));
    Rows rows = {0};
    Names names = all_modules(p);
    for (size_t i = 0; i < names.count; i++)
        pl_add_row(p, &rows, module_term(p, names.items[i]), NULL, NULL);
    return pl_rows(g, rows);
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
static Term *module_property(Pl *p, Name module, unsigned i) {
    const PlModule *m = known(p, module);
    Term *value = NULL;
    switch (i) {
    case CLASS:
        value = atom(p, m ? m->class : module && !strcmp(module, "system") ? "system" : "user");
        break;
    case TEXT_FILE: value = m && m->file ? atom(p, m->file) : NULL; break;
    case TEXT_LINE: value = m && m->file ? integer(p, m->line) : NULL; break;
    case EXPORTS:
        value = nil(p);
        for (size_t b = 0; b < PL_PRED_BUCKETS; b++)
            for (const Pred *pred = p->preds[b]; pred; pred = pred->next)
                if (pred->module == module && pred->exported)
                    value = cons(p, pl_indicator(p, pred->name, pred->arity), value);
        break;
    case EXPORTED_OPERATORS:
        value = m && m->operators ? pl_copy(p, p->heap, m->operators, false) : nil(p);
        break;
    case SIZE:
    case PROGRAM_SIZE: {
        size_t bytes = program_size(p, module);
        value = integer(p, (int64_t)(bytes + (i == SIZE ? sizeof(*m) : 0)));
        break;
    }
    case PROGRAM_SPACE:
        value = m && m->limit ? integer(p, (int64_t)m->limit) : NULL;
        break;
    case GENERATION: {
        uint64_t last = 0;
        for (size_t b = 0; b < PL_PRED_BUCKETS; b++)
            for (const Pred *pred = p->preds[b]; pred; pred = pred->next)
                if (pred->module == module && !pred->imported && pred->revision > last)
                    last = pred->revision;
        value = integer(p, (int64_t)last);
        break;
    }
    }
    return value ? unary(p, properties[i], value) : NULL;
}
bool pl_module_property(Pl *p, Goal *g, Term *t) {
    Term *module = arg(t, 0), *prop = arg(t, 1);
    unsigned i = 0, end = MODULE_PROPERTIES;
    if (pl_tag(prop) != VARIABLE) {
        while (i < end && !has(prop, properties[i], 1))
            i++;
        end = i < end ? i + 1 : 0;
    }
    if (i >= end)
        return false;
    Name name = NULL;
    Names names = {&name, 1, 1};
    if (pl_tag(module) == VARIABLE)
        names = all_modules(p);
    else if (!is_atom(module))
        return end - i == 1 && pl_type(p, "atom", module);
    else if (!module_name(p, module, &name) || !exists(p, name))
        return false;
    Rows rows = {0};
    for (size_t k = 0; k < names.count; k++)
        for (unsigned j = i; j < end; j++) {
            Term *value = module_property(p, names.items[k], j);
            if (value)
                pl_add_row(p, &rows, module_term(p, names.items[k]), value, NULL);
        }
    return pl_rows(g, rows);
}
static bool would_cycle(Pl *p, Name module, Name base) {
    return inherits(p, base, module) &&
           !pl_permission(p, "add_import", "module", module_term(p, module));
}
bool pl_set_module(Pl *p, Goal *g, Term *t) {
    (void)g;
    Name module = NULL, base = NULL;
    Term *prop = pl_strip_module(p, arg(t, 0), &module);
    if (!prop)
        return false;
    if (pl_tag(prop) == VARIABLE)
        return pl_instantiation(p);
    if (pl_arity(prop) != 1)
        return pl_type(p, "module_property", prop);
    Term *value = arg(prop, 0);
    bool class = has(prop, "class", 1), space = has(prop, "program_space", 1);
    if (!class && !space && !has(prop, "base", 1))
        return pl_domain(p, "module_property", prop);
    if (pl_tag(value) == VARIABLE)
        return pl_instantiation(p);
    if (space) {
        if (pl_tag(value) != INTEGER)
            return pl_type(p, "integer", value);
        if (pl_i64(value) < 0)
            return pl_domain(p, "not_less_than_zero", value);
        size_t limit = (size_t)pl_i64(value), used = program_size(p, module);
        if (limit && used > limit)
            return pl_permission(p, "limit", "program_space", module_term(p, module));
        PlModule *m = pl_module(p, module);
        m->limit = limit;
        m->filled = used;
        p->limits_programs |= limit != 0;
        return true;
    }
    if (!is_atom(value))
        return pl_type(p, "atom", value);
    if (class) {
        for (size_t i = 0; i < sizeof(classes) / sizeof(*classes); i++)
            if (has(value, classes[i], 0)) {
                pl_module(p, module)->class = classes[i];
                return true;
            }
        return pl_domain(p, "module_class", value);
    }
    if (!module_name(p, value, &base) || would_cycle(p, module, base))
        return false;
    pl_module(p, base);
    set_bases(p, pl_module(p, module), &base, 1);
    return true;
}

bool pl_import_modules(Pl *p, Goal *g, Term *t) {
    Name module = NULL;
    if (!module_name(p, arg(t, 0), &module))
        return false;
    const PlModule *m = pl_module(p, module);
    Rows rows = {0};
    for (size_t i = 0; i < m->bases.count; i++)
        pl_add_row(p, &rows, arg(t, 0), module_term(p, m->bases.items[i]), NULL);
    return pl_rows(g, rows);
}
bool pl_add_import_module(Pl *p, Goal *g, Term *t) {
    (void)g;
    Name module = NULL, base = NULL;
    Term *where = arg(t, 2);
    if (!module_name(p, arg(t, 0), &module) || !module_name(p, arg(t, 1), &base))
        return false;
    if (pl_tag(where) == VARIABLE)
        return pl_instantiation(p);
    if (!is_atom(where))
        return pl_type(p, "atom", where);
    if (would_cycle(p, module, base))
        return false;
    PlModule *m = pl_module(p, module);
    size_t n = m->bases.count;
    for (size_t i = 0; i < n; i++)
        if (m->bases.items[i] == base)
            return true;
    pl_module(p, base);
    Name *names = pl_raw(p->heap, (n + 1) * sizeof(*names));
    bool first = has(where, "start", 0);
    names[first ? 0 : n] = base;
    for (size_t i = 0; i < n; i++)
        names[i + first] = m->bases.items[i];
    set_bases(p, m, names, n + 1);
    return true;
}
bool pl_delete_import_module(Pl *p, Goal *g, Term *t) {
    (void)g;
    Name module = NULL, base = NULL;
    if (!module_name(p, arg(t, 0), &module) || !module_name(p, arg(t, 1), &base))
        return false;
    PlModule *m = pl_module(p, module);
    size_t n = m->bases.count, kept = 0;
    Name *names = pl_raw(p->heap, (n + 1) * sizeof(*names));
    for (size_t i = 0; i < n; i++)
        if (m->bases.items[i] != base)
            names[kept++] = m->bases.items[i];
    if (kept == n)
        return false;
    set_bases(p, m, names, kept);
    return true;
}

/* export/1 and import/1 name predicates one by one or joined by commas. */
static bool share(Pl *p, Name context, Term *spec, bool import) {
    Name module = context;
    Term *inner = pl_strip_module(p, spec, &module);
    if (!inner)
        return false;
    if (has(inner, ",", 2)) {
        for (; has(inner, ",", 2); inner = arg(inner, 1))
            if (!share(p, import ? context : module, arg(inner, 0), import))
                return false;
        return share(p, import ? context : module, inner, import);
    }
    if (pl_tag(inner) == VARIABLE)
        return pl_instantiation(p);
    if (import && pl_callable(inner) && !has(inner, "/", 2) && !has(inner, "//", 2))
        inner = pl_indicator(p, pl_name(inner), pl_arity(inner));
    Pred *pred = pl_by_indicator(p, binary(p, ":", module_term(p, module), inner), true);
    if (!pred)
        return false;
    if (!import)
        return pred->exported = true;
    if (module == context)
        return true;
    if (!pred->exported)
        fprintf(p->err, "warning: import/1: %s:%s/%u is not exported (still imported into %s)\n",
                module ? module : "user", pred->name, pred->arity, context ? context : "user");
    return pl_import_predicate(p, context, module, pred, pred->name, true);
}
/* The argument carries the module of the goal. What is imported names its
 * own, so that M:PI alone comes from a goal of user. */
static bool share_all(Pl *p, Term *spec, bool import) {
    Name context = NULL;
    Term *inner = has(spec, ":", 2) && is_atom(arg(spec, 0)) ? arg(spec, 1) : NULL;
    if (inner && (!import || has(inner, ":", 2) || has(inner, ",", 2) || pl_is_cell(p, inner))) {
        context = has(arg(spec, 0), "user", 0) ? NULL : pl_name(arg(spec, 0));
        spec = inner;
    }
    if (import && pl_is_cell(p, spec)) {
        Term **items;
        size_t n;
        if (!pl_items(p, spec, false, &items, &n))
            return false;
        for (size_t i = 0; i < n; i++)
            if (!share(p, context, items[i], true))
                return false;
        return true;
    }
    return share(p, context, spec, import);
}
bool pl_export(Pl *p, Goal *g, Term *t) {
    (void)g;
    return share_all(p, arg(t, 0), false);
}
bool pl_import(Pl *p, Goal *g, Term *t) {
    (void)g;
    return share_all(p, arg(t, 0), true);
}

/* Goals that ask in which module they run have it in front of their first
 * argument. */
bool pl_context_module(Pl *p, Goal *g, Term *t) {
    (void)g;
    Term *x = arg(t, 0);
    bool inside = has(x, ":", 2) && is_atom(arg(x, 0));
    return unify(p, inside ? arg(x, 1) : x, inside ? arg(x, 0) : atom(p, "user"));
}
bool pl_source_modules(Pl *p, Goal *g, Term *t) {
    (void)g;
    Term *new = arg(t, pl_arity(t) - 1);
    Name name = NULL;
    if (has(t, "$current_source_module", 1))
        return unify(p, new, module_term(p, pl_source_module(p)));
    if (has(t, "$current_typein_module", 1))
        return unify(p, new, module_term(p, p->typein));
    if (pl_arity(t) == 2 && !unify(p, arg(t, 0), module_term(p, pl_source_module(p))))
        return false;
    if (!module_name(p, new, &name))
        return false;
    if (has(t, "module", 1)) {
        if (!exists(p, name))
            fprintf(p->err, "warning: %s is not a current module (created)\n", name);
        p->typein = name;
    } else
        pl_set_source_module(p, name);
    pl_module(p, name);
    return true;
}
