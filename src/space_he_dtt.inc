/* ── HE's dependent typing: the he-dtt profile ─────────────────────────── */
/*
 * The he-dtt profile types HE programs as the Rust dependent-types edition
 * of Hyperon Experimental does (its lib/src/metta/types.rs, specified by the
 * Typing section of its docs/metta.md), rule by rule:
 *
 *  1. Declared types: a row (: subject type) types an atom only when the
 *     atom is an instance of the subject; the atom's variables are held.
 *  2. Variables: a variable has one type wherever it occurs, its variable
 *     type; while the interpreter checks the values it passes and returns, a
 *     free variable has no type.
 *  3. Tuples: a tuple has the tuple of its parts' types, the parts agreeing
 *     about their variables. A tuple reading requires a non-callable head.
 *  4. Applications: a position (: $x T) binds $x to the argument as written.
 *  5. Conversion: types are compared up to deterministic evaluation of the
 *     space's equations and the pure built-ins, their variables held fixed.
 *  6. Equations: an equation is checked with the pattern's variables and its
 *     typing's type variables held fixed.
 *  7. Let: let is the application of a function (-> (: $x A) T) to its value.
 *  8. Gradual types: %Undefined% and Atom are gradual.
 *
 * The functions keep the Rust names, prefixed dtt_. Unification has one most
 * general unifier, so where Rust carries a set of bindings this carries one.
 */

typedef enum { DTT_VALUE = 0, DTT_APPLICATION, DTT_ERROR } DttKind;

typedef struct {
    Bindings vars;
    /* An arena-owned vector of types required to remain non-callable. */
    Atom *tuple_heads;
} DttContext;

/* One typing of an atom: its type, how it was found, and the types it gives
 * the atom's variables, as bindings of their variable types. An error's
 * type is the failing function's type, and `error` is its Error atom. */
typedef struct {
    Atom *type;
    Atom *error;
    Bindings vars;
    Atom *tuple_heads;
    DttKind kind;
} DttTyping;

typedef struct {
    DttTyping *items;
    uint32_t len, cap;
} DttTypings;

typedef struct {
    Atom **items;
    uint32_t len, cap;
} DttAtoms;

typedef struct {
    Space *space;
    Arena *arena;
    CettaTypeInferenceBudget *budget;
    /* A structural query's subject, which its own type rows do not type:
     * HE's evaluation checks an application through its head alone. */
    const Atom *rowless;
} Dtt;

/* The interpreter's checks of the values it passes and returns (Rust's
 * ValueTyping), the typing of a pattern (PatternTyping), and a type's
 * normalization, during which types compare as written (CONVERTING). */
static _Thread_local bool g_dtt_values;
static _Thread_local bool g_dtt_patterns;
static _Thread_local bool g_dtt_converting;
/* Held and rigid symbols are named by the depth of their scope, so a scope
 * reuses its names after the scope ends and never meets an outer one's. */
static _Thread_local uint32_t g_dtt_scope;
/* The bound on subtype derivations (HE-fixed's max-type-depth): how many
 * rounds of supertypes a closure may add, 0 for no bound. */
_Thread_local uint32_t g_space_he_dtt_type_depth;
/* Whether the query is one of HE's own eager steps, which take that bound
 * as it is (dtt_closure_bound). */
static _Thread_local bool g_dtt_exact;
/* The errors that left the last interpreter query's enumeration unfinished,
 * in the order the enumeration reached them. */
static _Thread_local Atom **g_dtt_unfinished;
static _Thread_local uint32_t g_dtt_unfinished_cap;
_Thread_local uint32_t g_space_he_dtt_unfinished_len;
/* A cast of an expression value asks for its application typings only (see
 * space_he_dtt_valid_types). */
_Thread_local bool g_space_he_dtt_applications;
/* The variable type of each variable typed by the current query. */
typedef struct {
    VarId var;
    VarId type;
} DttVarType;
/* While set, a valid application typing is the function type its bindings
 * give, for the interpreter's check of the call. */
static _Thread_local bool g_dtt_call_signatures;
static _Thread_local bool *g_dtt_call_deferred;
static _Thread_local DttVarType *g_dtt_var_types;
static _Thread_local uint32_t g_dtt_var_types_len, g_dtt_var_types_cap;
static _Thread_local uint32_t g_dtt_queries;

static void dtt_atom_types(Dtt *d, Atom *atom, DttTypings *out,
                           bool undefined_if_empty);
static void dtt_iter_term_types(Dtt *d, Atom *part, DttTypings *out);
static void dtt_head_type(Dtt *d, DttTyping *typing);
static bool dtt_match_types_conv(Dtt *d, Atom *left, Atom *right,
                                 const Bindings *bindings, Bindings *out);
static Atom *dtt_type_normal_form(Dtt *d, Atom *type);

/* ── Received values ───────────────────────────────────────────────────── */

/* The unknown value of an argument which a dependent position's binder
 * names where the checker cannot know it. It is one atom of the position's
 * type, which no step decides anything about, as a held variable: it is
 * equal only to itself, so a check which reads it holds only where it holds
 * for every value. It shows as (value-of argument). A call whose check met
 * one evaluates with it open (space_he_dtt_open_unknowns). */
typedef struct {
    const CettaStructuralClass *type;
    size_t references;
    uint64_t id;
    Arena arena;
    Atom *argument;
    Atom *value_type;
    char *text;
} DttReceivedValue;

/* How many unknown values have been made: each one's number. */
static _Thread_local uint64_t g_dtt_unknowns_made;
/* How many argument evaluations are nested in one another now: while one
 * runs, operations conversion may not run are stopped too. */
static _Thread_local uint32_t g_dtt_argument_depth;

static const CettaStructuralClass dtt_received_class;

static void dtt_received_retain(void *value) {
    __atomic_add_fetch(&((DttReceivedValue *)value)->references, 1u, __ATOMIC_RELAXED);
}

static void dtt_received_release(void *value) {
    DttReceivedValue *received = value;
    if (__atomic_sub_fetch(&received->references, 1u, __ATOMIC_ACQ_REL) != 0u)
        return;
    arena_free(&received->arena);
    free(received->text);
    free(received);
}

static bool dtt_received_equal(const void *left, const void *right) {
    return left == right;
}

static int dtt_received_compare(const void *left, const void *right) {
    uint64_t l = ((const DttReceivedValue *)left)->id;
    uint64_t r = ((const DttReceivedValue *)right)->id;
    return l < r ? -1 : l > r;
}

static uint64_t dtt_received_hash(const void *value) {
    return ((const DttReceivedValue *)value)->id * 0x9E3779B97F4A7C15ull;
}

static size_t dtt_received_display(const void *value, char *buffer, size_t capacity) {
    return (size_t)snprintf(buffer, capacity, "%s",
                            ((const DttReceivedValue *)value)->text);
}

static Atom *dtt_received_inspect(const void *value, Arena *arena) {
    const DttReceivedValue *received = value;
    return atom_expr2(arena, atom_symbol(arena, "value-of"),
                      atom_deep_copy(arena, received->argument));
}

static size_t dtt_received_bytes(const void *value) {
    const DttReceivedValue *received = value;
    return sizeof(*received) + received->arena.reserved_bytes +
        (received->text ? strlen(received->text) + 1u : 0u);
}

static const CettaStructuralClass dtt_received_class = {
    "ReceivedValue", dtt_received_retain, dtt_received_release,
    dtt_received_equal, dtt_received_compare, dtt_received_hash,
    dtt_received_display, dtt_received_inspect, dtt_received_bytes,
};

static DttReceivedValue *dtt_received(const Atom *atom) {
    return atom_is_structural(atom) &&
        cetta_structural_class(atom->ground.ptr) == &dtt_received_class
        ? atom->ground.ptr : NULL;
}

/* A new unknown value of `type`, named after `argument`. */
static Atom *dtt_received_new(Arena *a, Atom *argument, Atom *type) {
    DttReceivedValue *received = calloc(1u, sizeof(*received));
    if (!received) return NULL;
    received->type = &dtt_received_class;
    received->references = 1u;
    received->id = g_dtt_unknowns_made++;
    arena_init_detached(&received->arena);
    received->argument = atom_deep_copy(&received->arena, argument);
    received->value_type = atom_deep_copy(&received->arena, type);
    char *shown = atom_to_string(a, argument);
    size_t length = (shown ? strlen(shown) : 0u) + sizeof("(value-of )");
    received->text = malloc(length);
    if (!received->argument || !received->value_type || !received->text) {
        dtt_received_release(received);
        return NULL;
    }
    snprintf(received->text, length, "(value-of %s)", shown ? shown : "");
    Atom *atom = atom_structural(a, received);
    dtt_received_release(received);
    return atom;
}

/* ── Small helpers ─────────────────────────────────────────────────────── */

static bool dtt_atoms_push(DttAtoms *list, Atom *atom) {
    if (list->len == list->cap) {
        uint32_t cap = list->cap ? list->cap * 2u : 8u;
        Atom **items = cetta_realloc(list->items, sizeof(*items) * cap);
        if (!items) return false;
        list->items = items;
        list->cap = cap;
    }
    list->items[list->len++] = atom;
    return true;
}

static bool dtt_atoms_has_var(const DttAtoms *list, const Atom *var) {
    for (uint32_t i = 0u; i < list->len; i++)
        if (var_id_eq(list->items[i]->var_id, var->var_id))
            return true;
    return false;
}

static void dtt_atoms_free(DttAtoms *list) {
    free(list->items);
    *list = (DttAtoms){0};
}

/* The distinct variables of `atom`, in order of first occurrence. */
static void dtt_collect_vars(Atom *atom, DttAtoms *out) {
    if (!atom || !atom_has_vars(atom)) return;
    if (atom->kind == ATOM_VAR) {
        if (!dtt_atoms_has_var(out, atom)) dtt_atoms_push(out, atom);
        return;
    }
    if (atom->kind == ATOM_EXPR)
        for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
            dtt_collect_vars(atom->expr.elems[i], out);
}

static bool dtt_is_func(const Atom *type) {
    return type && type->kind == ATOM_EXPR && type->expr.len > 1u &&
           atom_is_symbol_id(type->expr.elems[0], g_builtin_syms.arrow);
}

static bool dtt_is_reducible(const Atom *type) {
    return type && type->kind == ATOM_EXPR && type->expr.len > 0u;
}

static bool dtt_is_undefined(Atom *type) {
    return atom_is_symbol_id(type, g_builtin_syms.undefined_type);
}

static bool dtt_is_atom_type(Atom *type) {
    return atom_is_symbol_id(type, g_builtin_syms.atom);
}

static bool dtt_is_meta_type(Atom *type) {
    return atom_is_meta_type(type);
}

static Atom *dtt_meta_type(Arena *a, Atom *atom) {
    switch (atom->kind) {
    case ATOM_SYMBOL:
        return atom_symbol_id(a, atom_he_grounded_token(atom) ? g_builtin_syms.grounded
                                                               : g_builtin_syms.symbol);
    case ATOM_VAR: return atom_symbol_id(a, g_builtin_syms.variable);
    case ATOM_GROUNDED: return atom_symbol_id(a, g_builtin_syms.grounded);
    default: return atom_symbol_id(a, g_builtin_syms.expression);
    }
}

/* A meta-type asks for an atom's kind: Atom accepts any. */
static bool dtt_check_meta_type(Arena *a, Atom *atom, Atom *type) {
    return dtt_is_atom_type(type) || atom_eq(type, dtt_meta_type(a, atom));
}

static bool dtt_bindings_empty(const Bindings *b) {
    BindingsIterator it = {.bindings = b};
    Binding binding;
    return b->eq_len == 0u && !bindings_iterator_next(&it, &binding);
}

static Atom *dtt_apply(Arena *a, const Bindings *b, Atom *atom) {
    return bindings_apply_if_vars(b, a, atom);
}

static Atom *dtt_error(Arena *a, Atom *atom, Atom *reason) {
    return atom_error(a, atom, reason);
}

/* The bound a closure takes. HE's own steps take the program's bound, and
 * with none search without one, as HE does. An analysis of CeTTa's own,
 * which HE does not make, never searches further than HE's lazy checks
 * first do, and declines when that bound leaves its enumeration unfinished
 * (space_he_dtt_unfinished_pending). */
static uint32_t dtt_closure_bound(void) {
    return g_space_he_dtt_type_depth || g_dtt_exact ? g_space_he_dtt_type_depth
                                           : SPACE_HE_DTT_SEARCH_BOUND;
}

/* The error of an enumeration of `atom`'s types which the bound on
 * derivations left unfinished. */
static Atom *dtt_search_limit_error(Arena *a, Atom *atom) {
    return dtt_error(a, atom, atom_expr2(a, atom_symbol(a, "TypeSearchLimit"),
                                         atom_int(a, (int64_t)dtt_closure_bound())));
}

static bool dtt_error_is_search_limit(Atom *error) {
    if (!error || error->kind != ATOM_EXPR || error->expr.len != 3u)
        return false;
    Atom *reason = error->expr.elems[2];
    return atom_is_symbol_named(error->expr.elems[0], "Error") &&
        reason->kind == ATOM_EXPR && reason->expr.len != 0u &&
        atom_is_symbol_named(reason->expr.elems[0], "TypeSearchLimit");
}

static Atom *dtt_bad_arg_type(Arena *a, Atom *atom, int64_t index,
                              Atom *expected, Atom *actual) {
    Atom *elems[] = {atom_symbol(a, "BadArgType"), atom_int(a, index),
                     expected, actual};
    return dtt_error(a, atom, atom_expr(a, elems, 4u));
}

/* Replaces each variable of `values` by its value; the last pair for a
 * variable wins. */
static Atom *dtt_replace_vars(Arena *a, Atom *atom, Atom **vars, Atom **values,
                              uint32_t count) {
    if (!atom || count == 0u || !atom_has_vars(atom)) return atom;
    if (atom->kind == ATOM_VAR) {
        for (uint32_t i = count; i-- > 0u;)
            if (var_id_eq(vars[i]->var_id, atom->var_id))
                return values[i];
        return atom;
    }
    if (atom->kind != ATOM_EXPR) return atom;
    Atom **elems = NULL;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
        Atom *part = atom->expr.elems[i];
        Atom *next = dtt_replace_vars(a, part, vars, values, count);
        if (next != part && !elems) {
            elems = arena_alloc(a, sizeof(Atom *) * atom->expr.len);
            if (!elems) return atom;
            memcpy(elems, atom->expr.elems, sizeof(Atom *) * i);
        }
        if (elems) elems[i] = next;
    }
    return elems ? atom_expr(a, elems, atom->expr.len) : atom;
}

/* Replaces each symbol of `symbols` by its variable. */
static Atom *dtt_replace_symbols(Arena *a, Atom *atom, Atom **symbols,
                                 Atom **vars, uint32_t count) {
    if (!atom || count == 0u) return atom;
    if (atom->kind == ATOM_SYMBOL) {
        for (uint32_t i = 0u; i < count; i++)
            if (atom_eq(atom, symbols[i])) return vars[i];
        return atom;
    }
    if (atom->kind != ATOM_EXPR) return atom;
    Atom **elems = NULL;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
        Atom *part = atom->expr.elems[i];
        Atom *next = dtt_replace_symbols(a, part, symbols, vars, count);
        if (next != part && !elems) {
            elems = arena_alloc(a, sizeof(Atom *) * atom->expr.len);
            if (!elems) return atom;
            memcpy(elems, atom->expr.elems, sizeof(Atom *) * i);
        }
        if (elems) elems[i] = next;
    }
    return elems ? atom_expr(a, elems, atom->expr.len) : atom;
}

static bool dtt_mentions_symbol_prefix(Atom *atom, const char *prefix,
                                       size_t len) {
    if (!atom) return false;
    if (atom->kind == ATOM_SYMBOL) {
        const char *name = atom_symbol_bytes(atom);
        return name && strncmp(name, prefix, len) == 0;
    }
    if (atom->kind == ATOM_EXPR)
        for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
            if (dtt_mentions_symbol_prefix(atom->expr.elems[i], prefix, len))
                return true;
    return false;
}

/* ── Typings ───────────────────────────────────────────────────────────── */

static void dtt_typings_free(DttTypings *list) {
    for (uint32_t i = 0u; i < list->len; i++)
        bindings_free(&list->items[i].vars);
    free(list->items);
    *list = (DttTypings){0};
}

static bool dtt_typings_push_context(DttTypings *list, Atom *type, DttKind kind,
                                     Atom *error, const Bindings *vars,
                                     Atom *tuple_heads) {
    if (!type) return false;
    if (list->len == list->cap) {
        uint32_t cap = list->cap ? list->cap * 2u : 4u;
        DttTyping *items = cetta_realloc(list->items, sizeof(*items) * cap);
        if (!items) return false;
        list->items = items;
        list->cap = cap;
    }
    DttTyping *typing = &list->items[list->len];
    typing->type = type;
    typing->kind = kind;
    typing->error = error;
    typing->tuple_heads = tuple_heads;
    bindings_init(&typing->vars);
    if (vars && !bindings_copy(&typing->vars, vars)) {
        bindings_free(&typing->vars);
        return false;
    }
    list->len++;
    return true;
}

static bool dtt_typings_push(DttTypings *list, Atom *type, DttKind kind,
                             Atom *error, const Bindings *vars) {
    return dtt_typings_push_context(list, type, kind, error, vars, NULL);
}

static bool dtt_valid(const DttTyping *typing) {
    return typing->kind != DTT_ERROR;
}

static bool dtt_is_search_limit(const DttTyping *typing) {
    return typing->kind == DTT_ERROR && dtt_error_is_search_limit(typing->error);
}

/* The typings an enumeration yields before the bound stops it, from
 * `start`: all of them when it finished. */
static uint32_t dtt_values_before_limit(const DttTypings *list, uint32_t start) {
    uint32_t i = start;
    while (i < list->len && !dtt_is_search_limit(&list->items[i]))
        i++;
    return i;
}

/* Rust's get_atom_types_internal: an enumeration left unfinished answers
 * only the errors that stopped it. */
static void dtt_keep_search_limits(DttTypings *out, uint32_t start) {
    if (dtt_values_before_limit(out, start) == out->len)
        return;
    uint32_t kept = start;
    for (uint32_t i = start; i < out->len; i++) {
        DttTyping typing = out->items[i];
        bindings_free(&out->items[i].vars);
        if (dtt_is_search_limit(&typing)) {
            DttTyping *slot = &out->items[kept++];
            slot->type = typing.type;
            slot->kind = DTT_ERROR;
            slot->error = typing.error;
            slot->tuple_heads = NULL;
            bindings_init(&slot->vars);
        }
    }
    out->len = kept;
}

/* Two typings are equal when they give the same type the same way. */
static bool dtt_typing_same(const DttTyping *x, Atom *type, DttKind kind,
                            Atom *error) {
    return x->kind == kind && atom_eq(x->type, type) &&
           (kind != DTT_ERROR || atom_eq(x->error, error));
}

/* ── Variables and binders ─────────────────────────────────────────────── */

/* The type variable `$x:type` standing for the type of the term variable
 * `$x`: every occurrence of `$x` in a typed atom has this one type. */
static Atom *dtt_variable_type(Arena *a, Atom *var) {
    VarId type = VAR_ID_NONE;
    for (uint32_t i = 0u; i < g_dtt_var_types_len; i++)
        if (var_id_eq(g_dtt_var_types[i].var, var->var_id)) {
            type = g_dtt_var_types[i].type;
            break;
        }
    if (var_id_is_none(type)) {
        if (g_dtt_var_types_len == g_dtt_var_types_cap) {
            uint32_t cap = g_dtt_var_types_cap ? g_dtt_var_types_cap * 2u : 16u;
            DttVarType *items = cetta_realloc(g_dtt_var_types,
                                              sizeof(*items) * cap);
            if (!items) return NULL;
            g_dtt_var_types = items;
            g_dtt_var_types_cap = cap;
        }
        type = fresh_var_id();
        g_dtt_var_types[g_dtt_var_types_len++] = (DttVarType){var->var_id, type};
    }
    const char *name = symbol_bytes(g_symbols, atom_symbol_current_id(var));
    char spelling[256];
    snprintf(spelling, sizeof spelling, "%s:type", name ? name : "v");
    return atom_var_with_spelling(a, symbol_intern_cstr(g_symbols, spelling),
                                  type);
}

/* A dependent position (: $x T) names its argument $x. */
static Atom *dtt_binder(Atom *formal, Atom **type) {
    if (formal && formal->kind == ATOM_EXPR && formal->expr.len == 3u &&
        atom_is_symbol_id(formal->expr.elems[0], g_builtin_syms.colon) &&
        formal->expr.elems[1]->kind == ATOM_VAR) {
        if (type) *type = formal->expr.elems[2];
        return formal->expr.elems[1];
    }
    if (type) *type = formal;
    return NULL;
}

static bool dtt_contains_binder(Atom *atom) {
    if (!atom || atom->kind != ATOM_EXPR) return false;
    if (dtt_binder(atom, NULL)) return true;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
        if (dtt_contains_binder(atom->expr.elems[i])) return true;
    return false;
}

typedef struct {
    Atom **names, **fresh;
    uint32_t len, cap;
} DttScope;

static bool dtt_scope_push(DttScope *scope, Atom *name, Atom *fresh) {
    if (scope->len == scope->cap) {
        uint32_t cap = scope->cap ? scope->cap * 2u : 8u;
        Atom **names = cetta_realloc(scope->names, sizeof(Atom *) * cap);
        if (!names) return false;
        scope->names = names;
        Atom **fresh_items = cetta_realloc(scope->fresh, sizeof(Atom *) * cap);
        if (!fresh_items) return false;
        scope->fresh = fresh_items;
        scope->cap = cap;
    }
    scope->names[scope->len] = name;
    scope->fresh[scope->len] = fresh;
    scope->len++;
    return true;
}

/* A domain sees the outer scope and the earlier binders of its telescope;
 * a name of a later binder there is an error. */
static Atom *dtt_scope(Arena *a, Atom *atom, DttScope *bound,
                       DttAtoms *pending, Atom **reason) {
    if (!atom) return atom;
    if (atom->kind == ATOM_VAR) {
        for (uint32_t i = bound->len; i-- > 0u;)
            if (var_id_eq(bound->names[i]->var_id, atom->var_id))
                return bound->fresh[i];
        if (dtt_atoms_has_var(pending, atom)) {
            *reason = atom_expr2(a, atom_symbol(a, "InvalidDependentScope"),
                                 atom);
            return NULL;
        }
        return atom;
    }
    if (atom->kind != ATOM_EXPR) return atom;
    CettaExprLen len = atom->expr.len;
    Atom **elems = arena_alloc(a, sizeof(Atom *) * len);
    if (!elems) return NULL;
    if (dtt_is_func(atom)) {
        uint32_t bound_start = bound->len, pending_start = pending->len;
        for (CettaExprIndex i = 1u; i + 1u < len; i++) {
            Atom *binder = dtt_binder(atom->expr.elems[i], NULL);
            if (binder) dtt_atoms_push(pending, binder);
        }
        elems[0] = atom->expr.elems[0];
        for (CettaExprIndex i = 1u; i + 1u < len; i++) {
            Atom *domain = NULL;
            Atom *binder = dtt_binder(atom->expr.elems[i], &domain);
            Atom *scoped = dtt_scope(a, domain, bound, pending, reason);
            if (!scoped) return NULL;
            if (binder) {
                Atom *fresh = atom_var_with_spelling(
                    a, atom_symbol_current_id(binder), fresh_var_id());
                if (!dtt_scope_push(bound, binder, fresh)) return NULL;
                elems[i] = atom_expr3(a, atom->expr.elems[i]->expr.elems[0],
                                      fresh, scoped);
            } else {
                elems[i] = scoped;
            }
        }
        Atom *result = dtt_scope(a, atom->expr.elems[len - 1u], bound,
                                 pending, reason);
        if (!result) return NULL;
        elems[len - 1u] = result;
        bound->len = bound_start;
        pending->len = pending_start;
        return atom_expr(a, elems, len);
    }
    for (CettaExprIndex i = 0u; i < len; i++) {
        elems[i] = dtt_scope(a, atom->expr.elems[i], bound, pending, reason);
        if (!elems[i]) return NULL;
    }
    return atom_expr(a, elems, len);
}

/* Checks and freshens the binders of a type. NULL with *reason set when a
 * binder is used outside its scope. */
static Atom *dtt_scope_type(Arena *a, Atom *type, Atom **reason) {
    *reason = NULL;
    if (!dtt_contains_binder(type)) return type;
    DttScope bound = {0};
    DttAtoms pending = {0};
    Atom *scoped = dtt_scope(a, type, &bound, &pending, reason);
    free(bound.names);
    free(bound.fresh);
    dtt_atoms_free(&pending);
    if (!scoped && !*reason)
        *reason = atom_symbol(a, "InvalidDependentScope");
    return scoped;
}

/* The error of a declaration (: atom type) whose type uses a binder outside
 * its scope, or NULL. */
static Atom *dtt_declaration_scope_error(Arena *a, Atom *atom) {
    if (!atom || atom->kind != ATOM_EXPR || atom->expr.len != 3u ||
        !atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.colon))
        return NULL;
    Atom *reason = NULL;
    Atom *type = atom->expr.elems[2];
    if (dtt_scope_type(a, type, &reason)) return NULL;
    return dtt_error(a, type, reason);
}

/* A value typing, its binders checked and freshened. */
static bool dtt_push_value(Dtt *d, DttTypings *out, Atom *type,
                           const Bindings *vars) {
    Atom *reason = NULL;
    Atom *scoped = dtt_scope_type(d->arena, type, &reason);
    if (!scoped)
        return dtt_typings_push(out, type, DTT_ERROR,
                                dtt_error(d->arena, type, reason), NULL);
    return dtt_typings_push(out, scoped, DTT_VALUE, NULL, vars);
}

/* Variables of a type not bound by its own binders. */
static void dtt_free_type_vars_visit(Atom *atom, DttAtoms *bound,
                                     DttAtoms *free_vars) {
    if (!atom || !atom_has_vars(atom)) return;
    if (atom->kind == ATOM_VAR) {
        if (!dtt_atoms_has_var(bound, atom) && !dtt_atoms_has_var(free_vars, atom))
            dtt_atoms_push(free_vars, atom);
        return;
    }
    if (atom->kind != ATOM_EXPR) return;
    if (dtt_is_func(atom)) {
        uint32_t start = bound->len;
        CettaExprLen len = atom->expr.len;
        for (CettaExprIndex i = 1u; i + 1u < len; i++) {
            Atom *domain = NULL;
            Atom *binder = dtt_binder(atom->expr.elems[i], &domain);
            dtt_free_type_vars_visit(domain, bound, free_vars);
            if (binder) dtt_atoms_push(bound, binder);
        }
        dtt_free_type_vars_visit(atom->expr.elems[len - 1u], bound, free_vars);
        bound->len = start;
        return;
    }
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
        dtt_free_type_vars_visit(atom->expr.elems[i], bound, free_vars);
}

static void dtt_free_type_vars(Atom *type, DttAtoms *out) {
    if (!dtt_contains_binder(type)) {
        dtt_collect_vars(type, out);
        return;
    }
    DttAtoms bound = {0};
    dtt_free_type_vars_visit(type, &bound, out);
    dtt_atoms_free(&bound);
}

/* The context's bindings applied to a type's free variables only, so an
 * arrow keeps its binders. */
static Atom *dtt_instantiate_context_type(Arena *a, Atom *type,
                                          const Bindings *b) {
    if (!b || !atom_has_vars(type) || dtt_bindings_empty(b)) return type;
    if (!dtt_contains_binder(type)) return dtt_apply(a, b, type);
    DttAtoms free_vars = {0};
    dtt_free_type_vars(type, &free_vars);
    Atom **values = free_vars.len
        ? cetta_malloc(sizeof(Atom *) * free_vars.len) : NULL;
    uint32_t count = 0u;
    Atom **vars = free_vars.items;
    for (uint32_t i = 0u; i < free_vars.len; i++) {
        Atom *value = dtt_apply(a, b, free_vars.items[i]);
        if (value && !(value->kind == ATOM_VAR &&
                       var_id_eq(value->var_id, free_vars.items[i]->var_id))) {
            vars[count] = free_vars.items[i];
            values[count++] = value;
        }
    }
    Atom *result = dtt_replace_vars(a, type, vars, values, count);
    free(values);
    dtt_atoms_free(&free_vars);
    return result;
}

/* ── Held variables ────────────────────────────────────────────────────── */

/* Variables held fixed: each stands for one unknown atom, which matching
 * and evaluation may not choose. A held variable is a fresh symbol. */
typedef struct {
    Atom **vars;
    Atom **symbols;
    uint32_t len;
} DttHeld;

/* The held scopes alive now, innermost last: a held variable is known by
 * its symbol's identity in one of them, so an ordinary symbol keeps its
 * meaning. */
static _Thread_local const DttHeld **g_dtt_held_live;
static _Thread_local uint32_t g_dtt_held_live_len, g_dtt_held_live_cap;

static void dtt_held_enter(const DttHeld *held) {
    if (g_dtt_held_live_len == g_dtt_held_live_cap) {
        g_dtt_held_live_cap = g_dtt_held_live_cap ? g_dtt_held_live_cap * 2u : 8u;
        g_dtt_held_live = cetta_realloc(g_dtt_held_live,
                                        sizeof(*g_dtt_held_live) * g_dtt_held_live_cap);
    }
    g_dtt_held_live[g_dtt_held_live_len++] = held;
}

static void dtt_held_leave(const DttHeld *held) {
    for (uint32_t i = g_dtt_held_live_len; i-- > 0u;) {
        if (g_dtt_held_live[i] != held) continue;
        memmove(g_dtt_held_live + i, g_dtt_held_live + i + 1u,
                sizeof(*g_dtt_held_live) * (g_dtt_held_live_len - i - 1u));
        g_dtt_held_live_len--;
        return;
    }
}

static void dtt_held_init(Arena *a, DttHeld *held, const DttAtoms *vars) {
    uint32_t depth = ++g_dtt_scope;
    held->len = 0u;
    held->vars = vars->len ? cetta_malloc(sizeof(Atom *) * vars->len) : NULL;
    held->symbols = vars->len ? cetta_malloc(sizeof(Atom *) * vars->len) : NULL;
    for (uint32_t i = 0u; i < vars->len; i++) {
        bool seen = false;
        for (uint32_t j = 0u; j < held->len && !seen; j++)
            seen = var_id_eq(held->vars[j]->var_id, vars->items[i]->var_id);
        if (seen) continue;
        char name[48];
        snprintf(name, sizeof name, "held:%u:%u", depth, held->len);
        held->vars[held->len] = vars->items[i];
        held->symbols[held->len] = atom_symbol(a, name);
        held->len++;
    }
    dtt_held_enter(held);
}

static void dtt_held_all(Arena *a, DttHeld *held, Atom *atom) {
    DttAtoms vars = {0};
    dtt_collect_vars(atom, &vars);
    dtt_held_init(a, held, &vars);
    dtt_atoms_free(&vars);
}

static void dtt_held_free(DttHeld *held) {
    dtt_held_leave(held);
    free(held->vars);
    free(held->symbols);
    held->vars = held->symbols = NULL;
    held->len = 0u;
    g_dtt_scope--;
}

static Atom *dtt_hold(Arena *a, const DttHeld *held, Atom *atom) {
    return dtt_replace_vars(a, atom, held->vars, held->symbols, held->len);
}

static Atom *dtt_release(Arena *a, const DttHeld *held, Atom *atom) {
    return dtt_replace_symbols(a, atom, held->symbols, held->vars, held->len);
}

/* ── Matching types: conversion ────────────────────────────────────────── */

static Atom *dtt_replace_undefined(Arena *a, Atom *atom) {
    if (!atom) return atom;
    if (atom->kind == ATOM_SYMBOL)
        return dtt_is_undefined(atom)
            ? atom_var_with_spelling(
                  a, symbol_intern_cstr(g_symbols, "unknown-type"),
                  fresh_var_id())
            : atom;
    if (atom->kind != ATOM_EXPR) return atom;
    Atom **elems = NULL;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
        Atom *part = atom->expr.elems[i];
        Atom *next = dtt_replace_undefined(a, part);
        if (next != part && !elems) {
            elems = arena_alloc(a, sizeof(Atom *) * atom->expr.len);
            if (!elems) return atom;
            memcpy(elems, atom->expr.elems, sizeof(Atom *) * i);
        }
        if (elems) elems[i] = next;
    }
    return elems ? atom_expr(a, elems, atom->expr.len) : atom;
}

static bool dtt_has_undefined(Atom *atom) {
    if (!atom) return false;
    if (atom->kind == ATOM_SYMBOL) return dtt_is_undefined(atom);
    if (atom->kind == ATOM_EXPR)
        for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
            if (dtt_has_undefined(atom->expr.elems[i])) return true;
    return false;
}

/* Each %Undefined% inside a type is an unknown type: a fresh variable,
 * which matches any type without binding the other side to a wildcard. A
 * space's type (Space kind) is HE's SpaceType. The right side is matched
 * first, so that a group of equal variables is named by a left one, as
 * HE's matcher names it. */
static bool dtt_match_type_terms(Arena *a, Atom *left, Atom *right,
                                 Bindings *b) {
    /* A type matches an identical type, even one containing a grounded atom
     * whose custom matching refuses itself, such as an empty space. */
    if (left == right || atom_eq(left, right)) return true;
    if (type_match_uses_space_class_bridge(left, right)) return true;
    if (dtt_has_undefined(left) || dtt_has_undefined(right)) {
        left = dtt_replace_undefined(a, left);
        right = dtt_replace_undefined(a, right);
    }
    return match_atoms(right, left, b, a);
}

typedef struct {
    Atom **vars, **values;
    uint32_t len, cap;
} DttValues;

static bool dtt_values_push(DttValues *list, Atom *var, Atom *value) {
    if (list->len == list->cap) {
        uint32_t cap = list->cap ? list->cap * 2u : 8u;
        Atom **vars = cetta_realloc(list->vars, sizeof(Atom *) * cap);
        if (!vars) return false;
        list->vars = vars;
        Atom **values = cetta_realloc(list->values, sizeof(Atom *) * cap);
        if (!values) return false;
        list->values = values;
        list->cap = cap;
    }
    list->vars[list->len] = var;
    list->values[list->len] = value;
    list->len++;
    return true;
}

/* Opens corresponding arrow binders with one rigid index. An arrow matched
 * as a whole by a variable keeps its binder syntax. */
static void dtt_open_type_pair(Arena *a, Atom *left, Atom *right,
                               DttValues *lv, DttValues *rv, uint32_t depth,
                               uint32_t *indices, Atom **lo, Atom **ro) {
    if (left && right && left->kind == ATOM_EXPR && right->kind == ATOM_EXPR &&
        left->expr.len == right->expr.len) {
        CettaExprLen len = left->expr.len;
        Atom **le = arena_alloc(a, sizeof(Atom *) * len);
        Atom **re = arena_alloc(a, sizeof(Atom *) * len);
        if (le && re) {
            if (dtt_is_func(left) && dtt_is_func(right)) {
                uint32_t lstart = lv->len, rstart = rv->len;
                le[0] = left->expr.elems[0];
                re[0] = right->expr.elems[0];
                for (CettaExprIndex i = 1u; i + 1u < len; i++) {
                    Atom *ld = NULL, *rd = NULL;
                    Atom *lb = dtt_binder(left->expr.elems[i], &ld);
                    Atom *rb = dtt_binder(right->expr.elems[i], &rd);
                    dtt_open_type_pair(a, ld, rd, lv, rv, depth, indices,
                                       &le[i], &re[i]);
                    if (lb || rb) {
                        char name[48];
                        snprintf(name, sizeof name, "rigid:%u:%u", depth,
                                 (*indices)++);
                        Atom *index = atom_symbol(a, name);
                        if (lb) dtt_values_push(lv, lb, index);
                        if (rb) dtt_values_push(rv, rb, index);
                    }
                }
                dtt_open_type_pair(a, left->expr.elems[len - 1u],
                                   right->expr.elems[len - 1u], lv, rv, depth,
                                   indices, &le[len - 1u], &re[len - 1u]);
                lv->len = lstart;
                rv->len = rstart;
            } else {
                for (CettaExprIndex i = 0u; i < len; i++)
                    dtt_open_type_pair(a, left->expr.elems[i],
                                       right->expr.elems[i], lv, rv, depth,
                                       indices, &le[i], &re[i]);
            }
            *lo = atom_expr(a, le, len);
            *ro = atom_expr(a, re, len);
            return;
        }
    }
    *lo = dtt_replace_vars(a, left, lv->vars, lv->values, lv->len);
    *ro = dtt_replace_vars(a, right, rv->vars, rv->values, rv->len);
}

/* Whether some variable of `atom` is bound to a term with a rigid index. */
static bool dtt_binds_rigid(Arena *a, const Bindings *b, Atom *atom,
                            const char *prefix, size_t len) {
    DttAtoms vars = {0};
    dtt_collect_vars(atom, &vars);
    bool found = false;
    for (uint32_t i = 0u; i < vars.len && !found; i++)
        found = dtt_mentions_symbol_prefix(dtt_apply(a, b, vars.items[i]),
                                           prefix, len);
    dtt_atoms_free(&vars);
    return found;
}

/* Rust's match_reducted_types: types unify, with corresponding binders
 * opened at one rigid index, whose solution no implicit type variable may
 * mention. `b` holds the current bindings and receives the result. */
static bool dtt_match_reducted_types(Arena *a, Atom *left, Atom *right,
                                     Bindings *b) {
    if (left && right && left->kind == ATOM_EXPR && right->kind == ATOM_EXPR &&
        (dtt_contains_binder(left) || dtt_contains_binder(right))) {
        DttValues lv = {0}, rv = {0};
        uint32_t depth = ++g_dtt_scope, indices = 0u;
        Atom *lo = NULL, *ro = NULL;
        dtt_open_type_pair(a, left, right, &lv, &rv, depth, &indices, &lo, &ro);
        free(lv.vars); free(lv.values); free(rv.vars); free(rv.values);
        bool ok = dtt_match_type_terms(a, lo, ro, b);
        if (ok && indices) {
            char prefix[32];
            int n = snprintf(prefix, sizeof prefix, "rigid:%u:", depth);
            Atom *both = atom_expr2(a, left, right);
            ok = !dtt_binds_rigid(a, b, both, prefix, (size_t)n);
        }
        g_dtt_scope--;
        return ok;
    }
    return dtt_match_type_terms(a, left, right, b);
}

static bool dtt_match_under(Arena *a, Atom *left, Atom *right,
                            const Bindings *bindings, Bindings *out) {
    bindings_init(out);
    if (!bindings_copy(out, bindings) ||
        !dtt_match_reducted_types(a, left, right, out) ||
        bindings_has_loop(out)) {
        bindings_free(out);
        return false;
    }
    return true;
}

/* The rule by which a comparison accepts types without matching them, which
 * it applies to their normal forms: none beyond Atom's fit, a parameter of
 * type Atom or %Undefined% (an argument's check), or Atom or %Undefined% on
 * either side (the interpreter's checks). */
typedef enum {
    DTT_ACCEPT_NONE = 0,
    DTT_ACCEPT_ANY_ARGUMENT,
    DTT_ACCEPT_WILDCARD,
} DttAccepts;

static bool dtt_is_wildcard(Atom *type) {
    return dtt_is_undefined(type) || dtt_is_atom_type(type);
}

static bool dtt_accepts(DttAccepts rule, Atom *left, Atom *right) {
    switch (rule) {
    case DTT_ACCEPT_ANY_ARGUMENT: return dtt_is_wildcard(right);
    case DTT_ACCEPT_WILDCARD: return dtt_is_wildcard(left) || dtt_is_wildcard(right);
    default: return false;
    }
}

/* A value of type Atom is an atom of unknown type and kind: it fits any
 * known type, as in the interpreter, but not a narrower meta-type. A type
 * which is still a variable takes Atom as its value by matching. */
static bool dtt_atom_fits(Atom *left, Atom *right) {
    bool left_known = !dtt_is_meta_type(left) && left->kind != ATOM_VAR;
    bool right_known = !dtt_is_meta_type(right) && right->kind != ATOM_VAR;
    return (dtt_is_atom_type(left) && right_known) ||
           (dtt_is_atom_type(right) && left_known);
}

/* Atom's fit, where it is known: a call which waits for a variable before it
 * can compute is not known yet. */
static bool dtt_fits(Dtt *d, Atom *left, Atom *right) {
    return dtt_atom_fits(left, right) &&
        !he_open_call(d->space, d->arena, left) &&
        !he_open_call(d->space, d->arena, right);
}

static bool dtt_accepted(const Bindings *bindings, Bindings *out) {
    bindings_init(out);
    if (!bindings_copy(out, bindings)) { bindings_free(out); return false; }
    return true;
}

/* Matches two types up to evaluation: the conversion rule. The bindings
 * reach the types' free variables only. Types which unify match as written.
 * Otherwise an atom of type Atom fits a type which is known: as written when
 * neither can compute, and otherwise as their normal forms, which the
 * check's own rule `accepts` then reads, or which are matched again. While
 * a type is normalized, types are not normalized, so a call which may
 * compute has no known form there. On success *out holds the bindings
 * extended by the match. */
static bool dtt_match_types_rule(Dtt *d, Atom *left, Atom *right,
                                 const Bindings *bindings, DttAccepts accepts,
                                 Bindings *out) {
    Arena *a = d->arena;
    left = dtt_instantiate_context_type(a, left, bindings);
    right = dtt_instantiate_context_type(a, right, bindings);
    if (dtt_match_under(a, left, right, bindings, out))
        return true;
    if (g_dtt_converting ||
        (!dtt_is_reducible(left) && !dtt_is_reducible(right)))
        return dtt_fits(d, left, right) &&
            !he_may_compute(d->space, a, left) &&
            !he_may_compute(d->space, a, right) &&
            dtt_accepted(bindings, out);
    Atom *left_normal = dtt_type_normal_form(d, left);
    Atom *right_normal = dtt_type_normal_form(d, right);
    if (atom_eq(left_normal, left) && atom_eq(right_normal, right))
        return dtt_fits(d, left, right) && dtt_accepted(bindings, out);
    if (dtt_accepts(accepts, left_normal, right_normal) ||
        dtt_fits(d, left_normal, right_normal))
        return dtt_accepted(bindings, out);
    return dtt_match_under(a, left_normal, right_normal, bindings, out);
}

static bool dtt_match_types_conv(Dtt *d, Atom *left, Atom *right,
                                 const Bindings *bindings, Bindings *out) {
    return dtt_match_types_rule(d, left, right, bindings, DTT_ACCEPT_NONE, out);
}

/* A held variable is open: evaluation may not decide anything about it, and
 * neither may it about an unknown received value. */
static bool dtt_is_held_symbol(const Atom *atom) {
    if (dtt_received(atom)) return true;
    if (atom->kind != ATOM_SYMBOL) return false;
    for (uint32_t i = 0u; i < g_dtt_held_live_len; i++)
        for (uint32_t j = 0u; j < g_dtt_held_live[i]->len; j++)
            if (atom_eq((Atom *)atom, g_dtt_held_live[i]->symbols[j])) return true;
    return false;
}

/* ── Conversion with unknowns ──────────────────────────────────────────── */

/* A type is converted with its variables held: each stands for one unknown
 * atom, and no step may decide anything about it. An equation applies only
 * if it applies for every value of the unknowns and no other equation
 * applies for some of them; a comparison runs only if it has one answer for
 * every value; `if` runs only on a known condition. A computation that would
 * decide something becomes an unknown itself, which each of its occurrences
 * stands for separately, since it may have several values; the steps around
 * it go on. Parts without unknowns are evaluated as anywhere else, and an
 * argument HE does not evaluate (an `Atom` parameter, or a meta-type its
 * kind meets) is left as written. */
typedef struct {
    Dtt *d;
    DttAtoms stuck_symbols, stuck;
    uint32_t fuel, values, depth;
    bool failed;
} DttConversion;

#define DTT_CONVERSION_STEPS 100000u
/* How deeply arguments may nest while they are brought to normal form. */
#define DTT_CONVERSION_DEPTH 2048u

static bool dtt_conv_is_stuck(DttConversion *c, Atom *atom) {
    if (atom->kind != ATOM_SYMBOL) return false;
    for (uint32_t i = 0u; i < c->stuck_symbols.len; i++)
        if (atom_eq(c->stuck_symbols.items[i], atom)) return true;
    return false;
}

static bool dtt_conv_holds_unknown(DttConversion *c, Atom *atom) {
    if (!atom) return false;
    if (dtt_received(atom)) return true;
    if (atom->kind == ATOM_SYMBOL)
        return dtt_is_held_symbol(atom) || dtt_conv_is_stuck(c, atom);
    if (atom->kind != ATOM_EXPR) return false;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
        if (dtt_conv_holds_unknown(c, atom->expr.elems[i])) return true;
    return false;
}

/* A fresh unknown for this evaluation of `computation`: a computation may
 * give a different value each time it runs, so the same unknown is the same
 * value only for the same evaluation. */
static Atom *dtt_conv_unknown(DttConversion *c, Atom *computation) {
    char name[48];
    snprintf(name, sizeof name, "held:stuck:%u:%u", g_dtt_scope, c->stuck.len);
    Atom *symbol = atom_symbol(c->d->arena, name);
    if (!symbol || !dtt_atoms_push(&c->stuck_symbols, symbol) ||
        !dtt_atoms_push(&c->stuck, computation)) {
        c->failed = true;
        return computation;
    }
    return symbol;
}

/* The atom for every value of its unknowns, each of them a variable, or for
 * one value of them, whatever it is, with each occurrence of a stuck
 * computation a symbol of its own. */
static Atom *dtt_conv_instance(DttConversion *c, Atom *atom, bool every_value,
                               DttAtoms *held, DttAtoms *vars) {
    Arena *a = c->d->arena;
    if (!atom) return atom;
    if (atom->kind == ATOM_EXPR) {
        Atom **elems = NULL;
        for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
            Atom *part = atom->expr.elems[i];
            Atom *next = dtt_conv_instance(c, part, every_value, held, vars);
            if (next != part && !elems) {
                elems = arena_alloc(a, sizeof(Atom *) * atom->expr.len);
                if (!elems) return atom;
                memcpy(elems, atom->expr.elems, sizeof(Atom *) * i);
            }
            if (elems) elems[i] = next;
        }
        return elems ? atom_expr(a, elems, atom->expr.len) : atom;
    }
    if (dtt_conv_is_stuck(c, atom)) {
        if (every_value) return atom_var_with_id(a, "unknown", fresh_var_id());
        char name[48];
        snprintf(name, sizeof name, "held:value:%u:%u", g_dtt_scope, c->values++);
        return atom_symbol(a, name);
    }
    if (!every_value || !dtt_is_held_symbol(atom)) return atom;
    for (uint32_t i = 0u; i < held->len; i++)
        if (atom_eq(held->items[i], atom)) return vars->items[i];
    Atom *var = atom_var_with_id(a, "unknown", fresh_var_id());
    if (!dtt_atoms_push(held, atom) || !dtt_atoms_push(vars, var))
        c->failed = true;
    return var;
}

static Atom *dtt_conv_opened(DttConversion *c, Atom *atom) {
    DttAtoms held = {0}, vars = {0};
    Atom *opened = dtt_conv_instance(c, atom, true, &held, &vars);
    dtt_atoms_free(&held);
    dtt_atoms_free(&vars);
    return opened;
}

static Atom *dtt_conv_frozen(DttConversion *c, Atom *atom) {
    return dtt_conv_instance(c, atom, false, NULL, NULL);
}

static CettaCount dtt_conv_applying(DttConversion *c, Atom *atom) {
    QueryResults qr;
    query_results_init(&qr);
    query_equations(c->d->space, atom, c->d->arena, &qr);
    CettaCount count = qr.len;
    query_results_free(&qr);
    return count;
}

/* Whether a comparison of `left` and `right` has one answer for every
 * value of their unknowns: they are the same atom, a held variable being one
 * atom and an unknown one evaluation, or they do not unify with each unknown
 * open, each evaluation of a computation standing for any atom. */
static bool dtt_conv_comparison_decided(DttConversion *c, Atom *left,
                                        Atom *right, bool *equal) {
    Arena *a = c->d->arena;
    if (atom_eq(left, right)) {
        *equal = true;
        return true;
    }
    Atom *pair[] = {left, right};
    Atom *opened = dtt_conv_opened(c, atom_expr(a, pair, 2u));
    Bindings b;
    bindings_init(&b);
    bool unify = match_atoms(opened->expr.elems[0], opened->expr.elems[1], &b, a);
    bindings_free(&b);
    *equal = false;
    return !unify;
}

static bool dtt_conv_is_native(Atom *head) {
    if (!head || head->kind != ATOM_SYMBOL) return false;
    if (atom_is_symbol_named(head, "->") || atom_is_symbol_named(head, ":") ||
        atom_is_symbol_named(head, ":<"))
        return false;
    SymbolId id = atom_symbol_current_id(head);
    return is_grounded_op(id) || symbol_id_is_builtin_for(id, CETTA_LANGUAGE_HE);
}

static bool dtt_conv_is_value_native(Atom *head) {
    static const char *const values[] = {
        "==", "+", "-", "*", "/", "%", "<", ">", "<=", ">=",
        "and", "or", "xor", "not",
    };
    for (size_t i = 0u; i < sizeof values / sizeof values[0]; i++)
        if (atom_is_symbol_named(head, values[i])) return true;
    return false;
}

/* A symbolic step can use an argument's evaluation rule only when the
 * signatures of this arity agree on it. Applicability may still depend on
 * the unknowns, so mixed demands leave the call as written. */
static bool dtt_conv_as_written(DttConversion *c, Atom *head, Atom *arg,
                                uint32_t index, uint32_t arity) {
    DttTypings types = {0};
    dtt_atom_types(c->d, head, &types, false);
    bool written = false, evaluated = false;
    for (uint32_t i = 0u; i < types.len && !(written && evaluated); i++) {
        Atom *type = types.items[i].type;
        if (!dtt_is_func(type) || type->expr.len != arity + 2u) continue;
        Atom *param = type->expr.elems[index + 1u];
        if (param->kind == ATOM_EXPR && param->expr.len == 3u &&
            atom_is_symbol_named(param->expr.elems[0], ":"))
            param = param->expr.elems[2];
        bool holds = dtt_is_atom_type(param) ||
            (!dtt_is_held_symbol(arg) && dtt_is_meta_type(param) &&
             dtt_check_meta_type(c->d->arena, arg, param));
        written |= holds;
        evaluated |= !holds;
    }
    dtt_typings_free(&types);
    if (written && evaluated) c->failed = true;
    return written;
}

static Atom *dtt_conv_normal(DttConversion *c, Atom *atom);

/* The application with each argument HE evaluates in normal form. */
static Atom *dtt_conv_arguments(DttConversion *c, Atom *atom) {
    Arena *a = c->d->arena;
    Atom *head = atom->expr.elems[0];
    uint32_t arity = (uint32_t)atom->expr.len - 1u;
    Atom **elems = NULL;
    for (CettaExprIndex i = 0u; i < atom->expr.len && !c->failed; i++) {
        Atom *part = atom->expr.elems[i];
        Atom *next = part;
        if (part->kind == ATOM_EXPR || dtt_is_held_symbol(part)) {
            bool written = i != 0u &&
                dtt_conv_as_written(c, head, part, (uint32_t)i - 1u, arity);
            if (c->failed) return atom;
            if (!written) next = dtt_conv_normal(c, part);
        }
        if (next != part && !elems) {
            elems = arena_alloc(a, sizeof(Atom *) * atom->expr.len);
            if (!elems) { c->failed = true; return atom; }
            memcpy(elems, atom->expr.elems, sizeof(Atom *) * i);
        }
        if (elems) elems[i] = next;
    }
    return elems ? atom_expr(a, elems, atom->expr.len) : atom;
}

/* Whether the atom calls a native that conversion may not run. */
static bool dtt_conv_mentions_forbidden(Atom *atom) {
    if (atom->kind != ATOM_EXPR || atom->expr.len == 0u) return false;
    Atom *head = atom->expr.elems[0];
    if (dtt_conv_is_native(head) &&
        !space_he_dtt_conversion_allows(atom_symbol_current_id(head)))
        return true;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
        if (dtt_conv_mentions_forbidden(atom->expr.elems[i])) return true;
    return false;
}

/* A built-in operation on atoms with unknowns: its result, or NULL with
 * `*next` the atom its evaluation goes on with. */
static Atom *dtt_conv_native(DttConversion *c, Atom *atom, Atom **next) {
    Arena *a = c->d->arena;
    Atom *head = atom->expr.elems[0];
    *next = NULL;
    if (atom_is_symbol_named(head, "if-equal") && atom->expr.len == 5u) {
        bool equal = false;
        if (!dtt_conv_comparison_decided(c, atom->expr.elems[1], atom->expr.elems[2], &equal))
            return dtt_conv_unknown(c, atom);
        *next = atom->expr.elems[equal ? 3u : 4u];
        return NULL;
    }
    if (atom_is_symbol_named(head, "if") && atom->expr.len == 4u) {
        Atom *condition = dtt_conv_normal(c, atom->expr.elems[1]);
        if (c->failed) return atom;
        if (atom_eq(condition, atom_true(a)) || atom_eq(condition, atom_bool(a, true))) {
            *next = atom->expr.elems[2];
            return NULL;
        }
        if (atom_eq(condition, atom_false(a)) || atom_eq(condition, atom_bool(a, false))) {
            *next = atom->expr.elems[3];
            return NULL;
        }
        Atom *elems[] = {head, condition, atom->expr.elems[2], atom->expr.elems[3]};
        return dtt_conv_unknown(c, atom_expr(a, elems, 4u));
    }
    /* A native conversion may not run, such as an effect, ends it: running
     * it later or dropping it would change what the type means. */
    if (!space_he_dtt_conversion_allows(atom_symbol_current_id(head))) {
        c->failed = true;
        return atom;
    }
    if (!dtt_conv_is_value_native(head)) {
        /* Its arguments are left as they are, so one HE would run that may
         * not run in conversion ends it here too. */
        if (dtt_conv_mentions_forbidden(atom)) {
            c->failed = true;
            return atom;
        }
        return dtt_conv_unknown(c, atom);
    }
    Atom *applied = dtt_conv_arguments(c, atom);
    if (c->failed) return atom;
    /* Eager operations need the values, including when both operands have
     * the same syntax. Only if-equal above compares held syntax. */
    if (dtt_conv_holds_unknown(c, applied))
        return dtt_conv_unknown(c, applied);
    *next = applied;
    return NULL;
}

/* One step of a computation with unknowns: its normal form, or NULL with
 * `*next` the atom its evaluation goes on with. */
static Atom *dtt_conv_step(DttConversion *c, Atom *atom, Atom **next) {
    *next = NULL;
    if (!dtt_conv_holds_unknown(c, atom)) {
        Atom *normal = NULL;
        if (space_session_type_normal_form &&
            space_session_type_normal_form(c->d->space, c->d->arena, atom, &normal) && normal)
            return normal;
        c->failed = true;
        return atom;
    }
    Atom *head = atom->expr.elems[0];
    /* A held variable at the head may stand for a constructor which holds
     * its arguments, so nothing is known about the expression either. */
    if (dtt_is_held_symbol(head)) return dtt_conv_unknown(c, atom);
    if (dtt_conv_is_native(head)) return dtt_conv_native(c, atom, next);
    Atom *applied = dtt_conv_arguments(c, atom);
    if (c->failed) return atom;
    if (!dtt_conv_holds_unknown(c, applied) || !dtt_is_reducible(applied)) {
        *next = applied;
        return NULL;
    }
    if (dtt_conv_holds_unknown(c, applied->expr.elems[0]) &&
        applied->expr.elems[0]->kind == ATOM_SYMBOL)
        return dtt_conv_unknown(c, applied);
    CettaCount each = dtt_conv_applying(c, dtt_conv_frozen(c, applied));
    if (dtt_conv_applying(c, dtt_conv_opened(c, applied)) > each)
        return dtt_conv_unknown(c, applied);
    if (each == 0u) return applied;
    QueryResults qr;
    query_results_init(&qr);
    query_equations(c->d->space, applied, c->d->arena, &qr);
    Atom *body = qr.len == 1u
        ? bindings_apply_if_vars(&qr.items[0].bindings, c->d->arena, qr.items[0].result)
        : NULL;
    if (body || qr.len == 0u) {
        query_results_free(&qr);
        if (!body) {
            c->failed = true;
            return atom;
        }
        *next = body;
        return NULL;
    }
    /* Several equations apply for every value of the unknowns: the call has
     * a normal form when their results, Empty ones dropped, are all one
     * atom and none is an error. */
    Atom *answer = NULL;
    for (CettaCount i = 0u; i < qr.len && !c->failed; i++) {
        Atom *branch = bindings_apply_if_vars(&qr.items[i].bindings, c->d->arena,
                                              qr.items[i].result);
        Atom *result = branch ? dtt_conv_normal(c, branch) : NULL;
        if (!result || atom_is_error(result) ||
            (answer && !atom_is_empty(result) && !atom_eq(result, answer)))
            c->failed = true;
        else if (!atom_is_empty(result) && !answer)
            answer = result;
    }
    query_results_free(&qr);
    if (c->failed || !answer) {
        c->failed = true;
        return atom;
    }
    return answer;
}

static Atom *dtt_conv_normal(DttConversion *c, Atom *atom) {
    if (c->depth >= DTT_CONVERSION_DEPTH) c->failed = true;
    if (c->failed) return atom;
    c->depth++;
    Atom *result = atom;
    while (!c->failed && dtt_is_reducible(result)) {
        if (c->fuel == 0u) {
            c->failed = true;
            break;
        }
        c->fuel--;
        Atom *next = NULL;
        Atom *normal = dtt_conv_step(c, result, &next);
        if (!next) {
            result = normal;
            break;
        }
        result = next;
    }
    c->depth--;
    /* An index names syntax. Each demand for its value can evaluate that
     * syntax independently once the index has been instantiated. */
    if (!c->failed && dtt_is_held_symbol(result))
        return dtt_conv_unknown(c, result);
    return result;
}

/* Stop at two occurrences. Restoration needs exactly one. */
static unsigned dtt_conv_occurrences(Atom *atom, Atom *symbol) {
    if (atom->kind != ATOM_EXPR) return atom_eq(atom, symbol) ? 1u : 0u;
    unsigned count = 0u;
    for (CettaExprIndex i = 0u; i < atom->expr.len && count < 2u; i++)
        count += dtt_conv_occurrences(atom->expr.elems[i], symbol);
    return count < 2u ? count : 2u;
}

/* A later suspension can contain an earlier one. Restore them in reverse
 * order and check the identity of each evaluation before writing it out. */
static Atom *dtt_conv_restore(DttConversion *c, Atom *result) {
    for (uint32_t i = c->stuck.len; i-- > 0u;) {
        if (dtt_conv_occurrences(result, c->stuck_symbols.items[i]) != 1u)
            return NULL;
        result = dtt_replace_symbols(c->d->arena, result, &c->stuck_symbols.items[i],
                                     &c->stuck.items[i], 1u);
    }
    return result;
}

/* The normal form of a type with its variables held, or NULL when its
 * evaluation stops, has several or no results, only errors, or exceeds the
 * step budget. */
static Atom *dtt_conv_whole(Dtt *d, Atom *type) {
    /* he and extended evaluate only the parts of a type without variables;
     * the steps that hold for every value of them are he-dtt's. */
    DttConversion none = {.d = d};
    if (!space_he_dtt_active() &&
        (atom_has_vars(type) || dtt_conv_holds_unknown(&none, type)))
        return NULL;
    DttHeld held;
    dtt_held_all(d->arena, &held, type);
    DttConversion c = {.d = d, .fuel = DTT_CONVERSION_STEPS};
    Atom *normal = dtt_conv_normal(&c, dtt_hold(d->arena, &held, type));
    normal = !c.failed && normal && !atom_is_empty(normal) && !atom_is_error(normal)
        ? dtt_conv_restore(&c, normal) : NULL;
    if (normal) normal = dtt_release(d->arena, &held, normal);
    dtt_atoms_free(&c.stuck_symbols);
    dtt_atoms_free(&c.stuck);
    dtt_held_free(&held);
    return normal;
}

/* Whether an atom is or has an application without variables, the only
 * part of a type which he and extended evaluate. */
static bool dtt_has_closed_application(Atom *atom) {
    if (!atom || atom->kind != ATOM_EXPR || atom->expr.len == 0u) return false;
    if (!atom_has_vars(atom)) return true;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
        if (dtt_has_closed_application(atom->expr.elems[i])) return true;
    return false;
}

/* Which argument positions of a non-empty expression its head may hold as
 * written: every one, for a head which is a variable, or an expression or
 * grounded atom of no known function type, which may stand for a
 * constructor which holds all of them, and otherwise each one which a
 * function type of the head, of the expression's arity, gives the type
 * `Atom` or `Expression`. held[i] is set for each held position i. */
static void dtt_held_positions(Dtt *d, Atom *expr, bool *held) {
    CettaExprLen len = expr->expr.len;
    Atom *head = expr->expr.elems[0];
    memset(held, 0, sizeof(bool) * len);
    /* A held type variable is a variable which the check keeps open. */
    bool unknown_head = head->kind == ATOM_VAR || dtt_is_held_symbol(head);
    if (!unknown_head && !atom_is_symbol_id(head, g_builtin_syms.arrow)) {
        DttTypings types = {0};
        dtt_iter_term_types(d, head, &types);
        bool functions = false;
        for (uint32_t t = 0u; t < types.len; t++) {
            DttTyping *typing = &types.items[t];
            if (!dtt_valid(typing)) continue;
            dtt_head_type(d, typing);
            if (!dtt_valid(typing) || !dtt_is_func(typing->type)) continue;
            functions = true;
            if (typing->type->expr.len != len + 1u) continue;
            for (CettaExprIndex i = 1u; i < len; i++) {
                Atom *domain = NULL;
                dtt_binder(typing->type->expr.elems[i], &domain);
                if (dtt_is_atom_type(domain) ||
                    atom_is_symbol_id(domain, g_builtin_syms.expression))
                    held[i] = true;
            }
        }
        dtt_typings_free(&types);
        unknown_head = head->kind != ATOM_SYMBOL && !functions;
    }
    if (unknown_head)
        for (CettaExprIndex i = 1u; i < len; i++) held[i] = true;
}

/* A type's normal form, part by part where the whole has none: the parts
 * are reduced as an application of the head receives them, so the head and
 * each argument which it may hold stay as written. he and extended evaluate
 * only applications without variables, so only an argument which has one
 * can change. */
static Atom *dtt_reduce_parts(Dtt *d, Atom *type) {
    if (!dtt_is_reducible(type)) return type;
    Atom *normal = dtt_conv_whole(d, type);
    if (normal) return normal;
    bool changes = space_he_dtt_active();
    for (CettaExprIndex i = 1u; i < type->expr.len && !changes; i++)
        changes = dtt_has_closed_application(type->expr.elems[i]);
    if (!changes) return type;
    bool held_inline[16];
    bool *held = type->expr.len <= 16u ? held_inline
        : arena_alloc(d->arena, sizeof(bool) * type->expr.len);
    if (!held) return type;
    dtt_held_positions(d, type, held);
    Atom **elems = NULL;
    for (CettaExprIndex i = 1u; i < type->expr.len; i++) {
        Atom *part = type->expr.elems[i];
        Atom *next = held[i] ? part : dtt_reduce_parts(d, part);
        if (next != part && !elems) {
            elems = arena_alloc(d->arena, sizeof(Atom *) * type->expr.len);
            if (!elems) return type;
            memcpy(elems, type->expr.elems, sizeof(Atom *) * i);
        }
        if (elems) elems[i] = next;
    }
    return elems ? atom_expr(d->arena, elems, type->expr.len) : type;
}

/* The normal form of a type: its result when evaluated with its variables
 * held, as above. With (= (plus Z $m) $m) and
 * (= (plus (S $k) $m) (S (plus $k $m))), (plus (S $n) Z) becomes
 * (S (plus $n Z)) and (plus Z $m) becomes $m, while (plus $n Z) stays; with
 * (= (F $x) (if (== $x True) Nat Bool)), (F $b) becomes neither Nat nor Bool.
 * A type whose evaluation stops, has no result, several results or only
 * errors, or exceeds the step budget is left as written, and its own parts
 * are brought to normal form in the same way. */
static Atom *dtt_type_normal_form(Dtt *d, Atom *type) {
    if (!dtt_is_reducible(type) || g_dtt_converting ||
        !space_session_type_normal_form)
        return type;
    g_dtt_converting = true;
    Atom *result = dtt_reduce_parts(d, type);
    g_dtt_converting = false;
    return result;
}

/* ── Contexts ──────────────────────────────────────────────────────────── */

static Atom *dtt_join_tuple_heads(Arena *a, Atom *left, Atom *right) {
    if (!left) return right;
    if (!right) return left;
    CettaExprLen len = left->expr.len + right->expr.len;
    Atom **items = arena_alloc(a, sizeof(*items) * len);
    memcpy(items, left->expr.elems, sizeof(*items) * left->expr.len);
    memcpy(items + left->expr.len, right->expr.elems, sizeof(*items) * right->expr.len);
    return atom_expr(a, items, len);
}

static bool dtt_tuple_head_is_data(Dtt *d, Atom *head, const Bindings *vars) {
    Atom *type = dtt_instantiate_context_type(d->arena, head, vars);
    return !dtt_is_func(type) &&
        (atom_eq(type, head) || !dtt_is_func(dtt_type_normal_form(d, type)));
}

static bool dtt_check_tuple_heads(Dtt *d, Atom *heads, const Bindings *vars,
                                  const DttHeld *held) {
    if (!heads) return true;
    for (CettaExprIndex i = 0u; i < heads->expr.len; i++) {
        Atom *head = heads->expr.elems[i];
        if (held) head = dtt_hold(d->arena, held, head);
        if (!dtt_tuple_head_is_data(d, head, vars)) return false;
    }
    return true;
}

static Atom *dtt_project_tuple_heads(Arena *a, Atom *heads, const Bindings *vars) {
    if (!heads) return NULL;
    Atom **items = arena_alloc(a, sizeof(*items) * heads->expr.len);
    CettaExprLen count = 0u;
    for (CettaExprIndex i = 0u; i < heads->expr.len; i++) {
        Atom *type = dtt_instantiate_context_type(a, heads->expr.elems[i], vars);
        if (atom_has_vars(type)) items[count++] = type;
    }
    return count ? atom_expr(a, items, count) : NULL;
}

static Atom *dtt_tuple_type_error(Arena *a, Atom *atom) {
    return dtt_error(a, atom, atom_symbol(a, "ConflictingVariableTypes"));
}

/* A binding of `var` to `value` added to *b, its values compared up to
 * conversion when they differ. */
static bool dtt_add_conv(Dtt *d, Bindings *b, Atom *var, Atom *value) {
    Arena *a = d->arena;
    Atom *current = dtt_apply(a, b, var);
    if (!current || (current->kind == ATOM_VAR &&
                     var_id_eq(current->var_id, var->var_id)))
        return bindings_add_var(b, var, value);
    Bindings converted;
    if (!dtt_match_types_conv(d, current, value, b, &converted))
        return false;
    bindings_free(b);
    *b = converted;
    return true;
}

/* Rust's merge_type_contexts: `right` merged into `left`, values that
 * differ compared up to conversion. */
/* On failure *out is left without anything to free. */
static bool dtt_merge(Dtt *d, const Bindings *left, const Bindings *right,
                      Bindings *out) {
    bindings_init(out);
    const Bindings *first = dtt_bindings_empty(left) ? right : left;
    if (!bindings_copy(out, first)) { bindings_free(out); return false; }
    if (first == right || dtt_bindings_empty(right)) {
        if (first == right && bindings_has_loop(out)) {
            bindings_free(out);
            return false;
        }
        return true;
    }
    BindingsIterator it = {.bindings = right};
    Binding binding;
    while (bindings_iterator_next(&it, &binding)) {
        Atom *var = atom_var_with_presentation(d->arena, binding.spelling,
                                               binding.name_key, binding.var_id);
        Atom *value = bindings_apply_value(right, d->arena, binding.value);
        if (!value || !dtt_add_conv(d, out, var, value) ||
            bindings_has_loop(out)) {
            bindings_free(out);
            return false;
        }
    }
    return true;
}

/* The types the bindings give the typed variables, each resolved. A type
 * equal only to other variables is recorded as one of them, a declaration's
 * type variable when there is one, so that it stays linked to it. */
static void dtt_resolved_variable_types(Arena *a, const Bindings *b,
                                        const DttAtoms *typed,
                                        Bindings *out) {
    bindings_init(out);
    for (uint32_t i = 0u; i < typed->len; i++) {
        Atom *var = typed->items[i];
        Atom *type = dtt_apply(a, b, var);
        if (!type) continue;
        if (type->kind == ATOM_VAR && var_id_eq(type->var_id, var->var_id)) {
            Atom *best = NULL;
            bool best_typed = true;
            const char *best_name = NULL;
            BindingsIterator it = {.bindings = b};
            Binding binding;
            while (bindings_iterator_next(&it, &binding)) {
                if (var_id_eq(binding.var_id, var->var_id)) continue;
                Atom *other = atom_var_with_presentation(
                    a, binding.spelling, binding.name_key, binding.var_id);
                Atom *resolved = dtt_apply(a, b, other);
                if (!resolved || !atom_eq(resolved, type)) continue;
                bool other_typed = dtt_atoms_has_var(typed, other);
                const char *name = symbol_bytes(g_symbols, binding.spelling);
                if (!best || (best_typed && !other_typed) ||
                    (best_typed == other_typed && name && best_name &&
                     strcmp(name, best_name) < 0)) {
                    best = other;
                    best_typed = other_typed;
                    best_name = name;
                }
            }
            if (!best) continue;
            type = best;
        }
        Bindings next;
        bindings_init(&next);
        if (bindings_copy(&next, out) && bindings_add_var(&next, var, type)) {
            bindings_free(out);
            *out = next;
        } else {
            bindings_free(&next);
        }
    }
}

/* The variable types of the distinct variables of `atom`. */
static void dtt_typed_vars(Arena *a, Atom *atom, DttAtoms *out) {
    DttAtoms vars = {0};
    dtt_collect_vars(atom, &vars);
    for (uint32_t i = 0u; i < vars.len; i++) {
        Atom *type = dtt_variable_type(a, vars.items[i]);
        if (type && !dtt_atoms_has_var(out, type)) dtt_atoms_push(out, type);
    }
    dtt_atoms_free(&vars);
}

/* ── Declared types ────────────────────────────────────────────────────── */

/* Rust's query_types_direct: the declared types of `atom`, from the rows
 * (: subject type) of which it is an instance. Its variables are held, so
 * a row does not type ($u $v) by choosing them. A grounded operation's
 * name has its own types. */
static void dtt_declared_types(Dtt *d, Atom *atom, DttAtoms *out) {
    Arena *a = d->arena;
    if (atom->kind == ATOM_SYMBOL) {
        Atom *const *grounded = NULL;
        uint32_t n = space_grounded_types(atom_symbol_current_id(atom), &grounded);
        if (n) {
            for (uint32_t i = 0u; i < n; i++)
                dtt_atoms_push(out, atom_has_vars(grounded[i])
                    ? cetta_instantiate_frame_syntax(a, grounded[i])
                    : grounded[i]);
            return;
        }
    }
    DttHeld held;
    dtt_held_all(a, &held, atom);
    Atom *type = atom_var(a, "%he-dtt-type");
    Atom *pattern = atom_expr3(a, atom_symbol_id(a, g_builtin_syms.colon),
                               dtt_hold(a, &held, atom), type);
    BindingSet found;
    binding_set_init(&found);
    space_query_conjunction(d->space, a, &pattern, 1u, NULL, &found);
    for (CettaCount i = 0u; i < found.len; i++) {
        Atom *value = dtt_apply(a, &found.items[i], type);
        if (!value || (value->kind == ATOM_VAR &&
                       var_id_eq(value->var_id, type->var_id)))
            continue;
        value = dtt_release(a, &held, value);
        if (dtt_is_undefined(value)) continue;
        dtt_atoms_push(out, atom_has_vars(value)
            ? cetta_instantiate_frame_syntax(a, value) : value);
    }
    binding_set_free(&found);
    dtt_held_free(&held);
}

/* Types followed by their supertypes, `types[from..]` closed as far as the
 * bound on derivations allows: true when it stopped the closure. */
static bool dtt_close_supertypes(Dtt *d, DttAtoms *types, uint32_t from) {
    if (types->len == from || !space_declares_subtypes(d->space))
        return false;
    HeTypings list = {0};
    for (uint32_t i = 0u; i < types->len; i++)
        he_typings_push(&list, types->items[i], false, HE_TYPING_NO_PARENT, NULL);
    HeClosureDepth depth = {dtt_closure_bound(), false};
    he_close_supertypes_guarded(d->space, d->arena, &list, from, d->budget,
                                NULL, NULL, &depth);
    for (uint32_t i = types->len; i < list.len; i++)
        dtt_atoms_push(types, list.items[i].type);
    he_typings_free(&list);
    return depth.hit;
}

/* ── Given types ───────────────────────────────────────────────────────── */

/* Typing of a body whose variables have the types that an equation's
 * pattern, or a let's value, gives them: the body is checked against those
 * types, and its uses of a variable are compared with its type rather than
 * set it. Keyed by each variable's type variable; the latest entry counts. */
typedef struct {
    Atom *type_var;
    Atom *type;
} DttGiven;

static _Thread_local DttGiven *g_dtt_given;
static _Thread_local uint32_t g_dtt_given_len, g_dtt_given_cap;
/* Set while a body is typed with given types: a nested body refuted there
 * reports its errors, and the outermost refuted body diagnoses. */
static _Thread_local bool g_dtt_typing_given;
/* Set while that diagnosis types a body on its own: nested bodies are then
 * typed on their own too, so the diagnosis does not branch. */
static _Thread_local bool g_dtt_diagnosing;

static Atom *dtt_given_type(const Atom *type_var) {
    if (!type_var || type_var->kind != ATOM_VAR) return NULL;
    for (uint32_t i = g_dtt_given_len; i-- > 0u;)
        if (var_id_eq(g_dtt_given[i].type_var->var_id, type_var->var_id))
            return g_dtt_given[i].type;
    return NULL;
}

/* ── Terms ─────────────────────────────────────────────────────────────── */

/* The typings of a term in which a variable has its variable type, or the
 * type given to it. While the interpreter checks values, a variable has no
 * type. */
static void dtt_iter_term_types(Dtt *d, Atom *part, DttTypings *out) {
    if (part->kind == ATOM_VAR && !g_dtt_values) {
        Atom *type = dtt_variable_type(d->arena, part);
        Atom *given = dtt_given_type(type);
        if (type) dtt_typings_push(out, given ? given : type, DTT_VALUE, NULL, NULL);
        return;
    }
    dtt_atom_types(d, part, out, false);
}

static void dtt_term_types(Dtt *d, Atom *term, DttTypings *out) {
    if (term->kind == ATOM_VAR) {
        dtt_iter_term_types(d, term, out);
        return;
    }
    uint32_t start = out->len;
    dtt_atom_types(d, term, out, true);
    dtt_keep_search_limits(out, start);
}

static void dtt_pattern_types(Dtt *d, Atom *pattern, DttTypings *out) {
    bool patterns = g_dtt_patterns;
    g_dtt_patterns = true;
    dtt_term_types(d, pattern, out);
    g_dtt_patterns = patterns;
}

/* The types of `body` while its variables have the `given` types. */
static void dtt_body_types_given(Dtt *d, Atom *body, const DttGiven *given,
                                 uint32_t count, DttTypings *out) {
    uint32_t base = g_dtt_given_len;
    if (g_dtt_given_len + count > g_dtt_given_cap) {
        uint32_t cap = g_dtt_given_cap ? g_dtt_given_cap : 16u;
        while (cap < g_dtt_given_len + count) cap *= 2u;
        DttGiven *items = cetta_realloc(g_dtt_given, sizeof(DttGiven) * cap);
        if (!items) return;
        g_dtt_given = items;
        g_dtt_given_cap = cap;
    }
    memcpy(g_dtt_given + g_dtt_given_len, given, sizeof(DttGiven) * count);
    g_dtt_given_len += count;
    bool typing = g_dtt_typing_given;
    g_dtt_typing_given = true;
    dtt_term_types(d, body, out);
    g_dtt_typing_given = typing;
    g_dtt_given_len = base;
}

/* The types of a body with given types, typed once for each distinct given
 * set within one equation or let. */
typedef struct {
    DttGiven *given;
    uint32_t count;
    DttTypings types;
} DttGivenEntry;

typedef struct {
    DttGivenEntry **items;
    uint32_t len, cap;
} DttGivenCache;

static const DttTypings *dtt_body_types_given_once(Dtt *d, Atom *body,
                                                   const DttGiven *given,
                                                   uint32_t count,
                                                   DttGivenCache *cache) {
    for (uint32_t e = 0u; e < cache->len; e++) {
        DttGivenEntry *entry = cache->items[e];
        bool same = entry->count == count;
        for (uint32_t i = 0u; i < count && same; i++)
            same = var_id_eq(entry->given[i].type_var->var_id,
                             given[i].type_var->var_id) &&
                atom_eq(entry->given[i].type, given[i].type);
        if (same) return &entry->types;
    }
    if (cache->len == cache->cap) {
        uint32_t cap = cache->cap ? cache->cap * 2u : 4u;
        DttGivenEntry **items = cetta_realloc(cache->items, sizeof(*items) * cap);
        if (!items) return NULL;
        cache->items = items;
        cache->cap = cap;
    }
    DttGivenEntry *entry = cetta_malloc(sizeof(*entry));
    if (!entry) return NULL;
    *entry = (DttGivenEntry){0};
    entry->given = cetta_malloc(sizeof(DttGiven) * count);
    if (!entry->given) { free(entry); return NULL; }
    memcpy(entry->given, given, sizeof(DttGiven) * count);
    entry->count = count;
    cache->items[cache->len++] = entry;
    dtt_body_types_given(d, body, given, count, &entry->types);
    return &entry->types;
}

static void dtt_given_cache_free(DttGivenCache *cache) {
    for (uint32_t e = 0u; e < cache->len; e++) {
        dtt_typings_free(&cache->items[e]->types);
        free(cache->items[e]->given);
        free(cache->items[e]);
    }
    free(cache->items);
    *cache = (DttGivenCache){0};
}

/* The types of `body` on its own, to show why a body refuted with given
 * types has none with them. */
static void dtt_body_types_diagnosed(Dtt *d, Atom *body, DttTypings *out) {
    bool diagnosing = g_dtt_diagnosing;
    g_dtt_diagnosing = true;
    dtt_term_types(d, body, out);
    g_dtt_diagnosing = diagnosing;
}

static bool dtt_any_valid(const DttTypings *typings) {
    for (uint32_t i = 0u; typings && i < typings->len; i++)
        if (dtt_valid(&typings->items[i])) return true;
    return false;
}

/* A body's typings, computed once when first asked: on its own (isolated)
 * or diagnosed. */
typedef struct {
    Atom *body;
    bool isolated_done, diagnosed_done;
    DttTypings isolated, diagnosed;
} DttLazyBody;

static const DttTypings *dtt_lazy_isolated(Dtt *d, DttLazyBody *lazy) {
    if (!lazy->isolated_done) {
        lazy->isolated_done = true;
        dtt_term_types(d, lazy->body, &lazy->isolated);
    }
    return &lazy->isolated;
}

static const DttTypings *dtt_lazy_diagnosed(Dtt *d, DttLazyBody *lazy) {
    if (!lazy->diagnosed_done) {
        lazy->diagnosed_done = true;
        dtt_body_types_diagnosed(d, lazy->body, &lazy->diagnosed);
    }
    return &lazy->diagnosed;
}

static void dtt_lazy_free(DttLazyBody *lazy) {
    dtt_typings_free(&lazy->isolated);
    dtt_typings_free(&lazy->diagnosed);
}

/* Whether an arrow of the pattern's head for its number of arguments writes
 * the result as Atom, so that a call returns the body as written. The arrows
 * are the head's types as a call finds them: declared, inherited from a
 * supertype, or computed. */
static bool dtt_result_written_as_atom(Dtt *d, Atom *pattern) {
    if (!pattern || pattern->kind != ATOM_EXPR || pattern->expr.len == 0u)
        return false;
    DttTypings types = {0};
    dtt_iter_term_types(d, pattern->expr.elems[0], &types);
    bool written = false;
    for (uint32_t i = 0u; i < types.len && !written; i++) {
        DttTyping *typing = &types.items[i];
        if (!dtt_valid(typing)) continue;
        dtt_head_type(d, typing);
        written = dtt_valid(typing) && dtt_is_func(typing->type) &&
            typing->type->expr.len == pattern->expr.len + 1u &&
            dtt_is_atom_type(typing->type->expr.elems[typing->type->expr.len - 1u]);
    }
    dtt_typings_free(&types);
    return written;
}

/* A head's type, as a function type when it converts to one. Only a
 * reducible type which is not an arrow as written is evaluated. */
static void dtt_head_type(Dtt *d, DttTyping *typing) {
    if (!dtt_valid(typing) || dtt_is_func(typing->type) ||
        !dtt_is_reducible(typing->type))
        return;
    Atom *normal = dtt_type_normal_form(d, typing->type);
    if (!dtt_is_func(normal)) return;
    Atom *reason = NULL;
    Atom *scoped = dtt_scope_type(d->arena, normal, &reason);
    if (scoped) {
        typing->type = scoped;
    } else {
        typing->kind = DTT_ERROR;
        typing->error = dtt_error(d->arena, normal, reason);
        typing->type = normal;
    }
}

/* ── What a binder names ───────────────────────────────────────────────── */

/* How a dependent position's binder names what the function receives,
 * which the interpreter keeps when it evaluates the arguments. */
typedef enum {
    /* A value the checker knows: the argument must evaluate to it. */
    DTT_NAMING_VALUE,
    /* An unknown value: the value the argument evaluates to becomes it. */
    DTT_NAMING_UNKNOWN,
    /* The argument as the function receives it: nothing is left to check. */
    DTT_NAMING_WRITTEN,
    /* A neutral term, which conversion takes to its value, for the check
     * only: when the call runs, the later types take the value received in
     * its place, and the result type must convert at the value as at it. */
    DTT_NAMING_NEUTRAL,
} DttNaming;

static bool dtt_mentions(const Atom *atom, const Atom *var) {
    if (!atom) return false;
    if (atom->kind == ATOM_VAR) return var_id_eq(atom->var_id, var->var_id);
    if (atom->kind != ATOM_EXPR) return false;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
        if (dtt_mentions(atom->expr.elems[i], var)) return true;
    return false;
}

/* The types a head has as a call finds them, each a function type when it
 * converts to one. */
static void dtt_head_types(Dtt *d, Atom *head, DttTypings *out) {
    dtt_iter_term_types(d, head, out);
    for (uint32_t i = 0u; i < out->len; i++)
        dtt_head_type(d, &out->items[i]);
}

/* Whether a function type of `len - 1` parameters, as an expression of
 * length `len` applies it, holds its parameter `position` as written. */
static bool dtt_type_holds(Atom *type, CettaExprLen len, CettaExprIndex position) {
    if (!dtt_is_func(type) || type->expr.len != len + 1u) return false;
    Atom *domain = NULL;
    dtt_binder(type->expr.elems[position], &domain);
    return dtt_is_atom_type(domain) ||
        atom_is_symbol_id(domain, g_builtin_syms.expression);
}

/* Whether evaluating an atom may compute: whether it, or a part of it which
 * its head does not hold, is a call which may compute. A position is held
 * only where every type of the head holds it. */
static bool dtt_computes(Dtt *d, Atom *atom) {
    if (he_may_compute(d->space, d->arena, atom)) return true;
    if (!atom || atom->kind != ATOM_EXPR || atom->expr.len == 0u) return false;
    DttTypings types = {0};
    dtt_head_types(d, atom->expr.elems[0], &types);
    uint32_t valid = 0u;
    for (uint32_t t = 0u; t < types.len; t++)
        valid += dtt_valid(&types.items[t]);
    bool computes = false;
    for (CettaExprIndex i = 0u; i < atom->expr.len && !computes; i++) {
        bool held = i != 0u && valid != 0u;
        for (uint32_t t = 0u; t < types.len && held; t++)
            if (dtt_valid(&types.items[t]))
                held = dtt_type_holds(types.items[t].type, atom->expr.len, i);
        computes = !held && dtt_computes(d, atom->expr.elems[i]);
    }
    dtt_typings_free(&types);
    return computes;
}

/* Whether `type` reads the syntax of what `binder` names: whether the binder
 * occurs in an argument which a type constructor's parameter of type Atom or
 * Expression holds as written, or in the head of an expression, which
 * decides which of its arguments are held. A head which is a variable, or an
 * expression or grounded atom of no known function type, may stand for a
 * constructor which holds all of them. */
static bool dtt_reads_syntax(Dtt *d, Atom *type, Atom *binder) {
    if (!type || type->kind != ATOM_EXPR || type->expr.len == 0u ||
        !dtt_mentions(type, binder))
        return false;
    bool held_inline[16];
    bool *held = type->expr.len <= 16u ? held_inline
        : arena_alloc(d->arena, sizeof(bool) * type->expr.len);
    if (!held) return true;
    dtt_held_positions(d, type, held);
    for (CettaExprIndex i = 0u; i < type->expr.len; i++) {
        Atom *child = type->expr.elems[i];
        if (dtt_mentions(child, binder) &&
            (i == 0u || held[i] || dtt_reads_syntax(d, child, binder)))
            return true;
    }
    return false;
}

/* Whether a later type mentions the binder only as an argument of a head
 * with one type, whose parameter there has the position's domain as its
 * type. */
static bool dtt_agrees(Dtt *d, Atom *type, Atom *binder, Atom *domain) {
    if (type->kind != ATOM_EXPR)
        return !(type->kind == ATOM_VAR && var_id_eq(type->var_id, binder->var_id));
    if (type->expr.len == 0u) return true;
    Atom *head = type->expr.elems[0];
    if (dtt_mentions(head, binder)) return false;
    DttTypings types = {0};
    dtt_head_types(d, head, &types);
    Atom *fn_type = types.len == 1u && dtt_valid(&types.items[0])
        ? types.items[0].type : NULL;
    bool agrees = true;
    for (CettaExprIndex i = 1u; i < type->expr.len && agrees; i++) {
        Atom *child = type->expr.elems[i];
        if (child->kind == ATOM_VAR && var_id_eq(child->var_id, binder->var_id)) {
            Atom *parameter = NULL;
            agrees = dtt_is_func(fn_type) && fn_type->expr.len == type->expr.len + 1u &&
                (dtt_binder(fn_type->expr.elems[i], &parameter), atom_eq(parameter, domain));
        } else {
            agrees = dtt_agrees(d, child, binder, domain);
        }
    }
    dtt_typings_free(&types);
    return agrees;
}

/* Whether conversion evaluates what a dependent position's binder names at
 * the demand the call evaluates the argument at. */
static bool dtt_demand_agrees(Dtt *d, Atom **later, uint32_t count, Atom *binder,
                              Atom *domain) {
    for (uint32_t i = 0u; i < count; i++)
        if (!dtt_agrees(d, later[i], binder, domain)) return false;
    return true;
}

/* Whether evaluating an expression gives the same results at every demand:
 * its head has one type, a function type of its arity whose result is a type
 * which neither has variables nor computes, nor is %Undefined% or
 * Expression, through which the interpreter passes on the caller's demand.
 * Then the demand neither chooses among types nor checks the results, and
 * the demands of the arguments are those of the type. */
static bool dtt_demand_free(Dtt *d, Atom *expr) {
    if (!expr || expr->kind != ATOM_EXPR || expr->expr.len == 0u) return false;
    Atom *head = expr->expr.elems[0];
    if (head->kind != ATOM_SYMBOL && head->kind != ATOM_GROUNDED) return false;
    DttTypings types = {0};
    dtt_head_types(d, head, &types);
    bool free_of_demand = false;
    if (types.len == 1u && dtt_valid(&types.items[0])) {
        Atom *type = types.items[0].type;
        if (dtt_is_func(type) && type->expr.len == expr->expr.len + 1u) {
            Atom *result = dtt_type_normal_form(d, type->expr.elems[type->expr.len - 1u]);
            free_of_demand = !atom_has_vars(result) && !dtt_is_undefined(result) &&
                !atom_is_symbol_id(result, g_builtin_syms.expression) &&
                !dtt_computes(d, result);
        }
    }
    dtt_typings_free(&types);
    return free_of_demand;
}

/* Argument evaluations nest when an argument calls a function whose binder
 * itself names an evaluated argument; deeper ones give no value. */
#define DTT_ARGUMENT_DEPTH_LIMIT 8u

/* The value of a closed argument at `demand`, as the call evaluates it, by
 * the bounded pure evaluation conversion uses, in the space as it is when
 * the call is checked: the atom which every result is, when there is at
 * least one. */
static Atom *dtt_evaluate_argument(Dtt *d, Atom *arg, Atom *demand) {
    if (g_dtt_argument_depth >= DTT_ARGUMENT_DEPTH_LIMIT ||
        !space_session_argument_value)
        return NULL;
    /* The evaluation checks its own calls as the interpreter does: the
     * views of the query that asked for it do not reach it. */
    bool signatures = g_dtt_call_signatures;
    bool *deferred = g_dtt_call_deferred;
    bool applications = g_space_he_dtt_applications;
    bool exact = g_dtt_exact;
    g_dtt_call_signatures = false;
    g_dtt_call_deferred = NULL;
    g_space_he_dtt_applications = false;
    g_dtt_exact = false;
    g_dtt_argument_depth++;
    Atom *value = NULL;
    bool found = space_session_argument_value(d->space, d->arena, arg, demand, &value);
    g_dtt_argument_depth--;
    g_dtt_call_signatures = signatures;
    g_dtt_call_deferred = deferred;
    g_space_he_dtt_applications = applications;
    g_dtt_exact = exact;
    return found ? value : NULL;
}

/* What a dependent position's binder names: what the function receives,
 * with how it names it (DttNaming). The checker and the interpreter, which
 * checks a call before it evaluates the arguments, both bind the binder to
 * it. A position whose domain is written Atom or Expression holds the
 * argument, and the binder names it as written. Every other position
 * receives the argument's value. A closed argument which computes nothing is
 * its own value, and the value of another closed argument is what evaluating
 * it at the type its position demands, as the call will, gives: results
 * which are all one atom without variables. A variable may stand for syntax
 * which computes once it has a value, so where a later type reads the
 * binder's syntax, an argument with variables has an unknown value.
 * Elsewhere it is named as written, a neutral term which conversion takes to
 * its value, where conversion evaluates it as the call does: a variable of a
 * pattern being typed, or one which an equation's pattern or a let's value
 * gives a type other than Atom or Expression, stands for a value as the
 * checker types it, and so does an argument over such variables which
 * computes nothing; an expression whose evaluation does not depend on its
 * demand qualifies, and so does any other variable which every later type
 * mentions where its parameter's type is the position's domain. Otherwise
 * the binder names an unknown value of the position's type. `later` are the
 * later parameter types and the result type; `b` the bindings of the
 * argument's typing, which apply to the argument too. NULL when no atom can
 * be made. */
static Atom *dtt_received_argument(Dtt *d, Atom *arg, Atom *domain, Atom *binder,
                                   Atom **later, uint32_t later_count,
                                   const Bindings *b, DttNaming *naming) {
    Arena *a = d->arena;
    arg = dtt_apply(a, b, arg);
    *naming = DTT_NAMING_WRITTEN;
    if (!arg || dtt_is_atom_type(domain) ||
        atom_is_symbol_id(domain, g_builtin_syms.expression))
        return arg;
    Atom **mentioning = arena_alloc(a, sizeof(Atom *) * (later_count + 1u));
    if (!mentioning) return NULL;
    uint32_t count = 0u;
    for (uint32_t i = 0u; i < later_count; i++) {
        Atom *type = NULL;
        dtt_binder(later[i], &type);
        type = dtt_instantiate_context_type(a, type, b);
        if (dtt_mentions(type, binder)) mentioning[count++] = type;
    }
    bool evaluated = (arg->kind == ATOM_EXPR && !atom_is_he_evaluated(arg)) ||
        arg->kind == ATOM_VAR;
    if (!evaluated || count == 0u) return arg;
    Atom *resolved = dtt_instantiate_context_type(a, domain, b);
    /* The demand the call evaluates the argument with: the position's type,
     * where a type variable whose value is a meta-type demands nothing. */
    Atom *demand = domain->kind == ATOM_VAR && dtt_is_meta_type(resolved)
        ? atom_undefined_type(a) : resolved;
    if (atom_has_vars(arg)) {
        bool syntax = false;
        for (uint32_t i = 0u; i < count && !syntax; i++)
            syntax = dtt_reads_syntax(d, mentioning[i], binder);
        if (!syntax) {
            DttAtoms vars = {0};
            dtt_collect_vars(arg, &vars);
            bool values = true;
            for (uint32_t i = 0u; i < vars.len && values && !g_dtt_patterns; i++) {
                Atom *given = dtt_given_type(dtt_variable_type(a, vars.items[i]));
                values = given && !dtt_is_atom_type(given) &&
                    !atom_is_symbol_id(given, g_builtin_syms.expression);
            }
            dtt_atoms_free(&vars);
            bool neutral = arg->kind == ATOM_VAR
                ? values || dtt_demand_agrees(d, mentioning, count, binder, demand)
                : (values && !dtt_computes(d, arg)) || dtt_demand_free(d, arg);
            if (neutral) {
                *naming = DTT_NAMING_NEUTRAL;
                return arg;
            }
        }
    } else {
        if (!dtt_computes(d, arg)) {
            *naming = DTT_NAMING_VALUE;
            return arg;
        }
        if (!atom_has_vars(demand)) {
            Atom *value = dtt_evaluate_argument(d, arg, demand);
            if (value && !atom_has_vars(value)) {
                *naming = DTT_NAMING_VALUE;
                return value;
            }
        }
    }
    *naming = DTT_NAMING_UNKNOWN;
    return dtt_received_new(a, arg, resolved);
}

/* ── Applications ──────────────────────────────────────────────────────── */

typedef struct {
    Dtt *d;
    Atom *atom;
    Atom *fn_type;
    Atom *ret;
    Atom **args;
    DttTypings *actual;
    Atom **expected;
    uint32_t count;
    const DttAtoms *typed;
    DttTypings *out;
    /* The equalities the arguments so far left for later ones to decide. */
    const HePending *pending;
} DttCheck;


static bool dtt_same_tuple_heads(Atom *left, Atom *right) {
    return left == right || (left && right && atom_eq(left, right));
}

static bool dtt_context_listed(DttContext *list, uint32_t len, const Bindings *b,
                               Atom *heads) {
    for (uint32_t i = 0u; i < len; i++)
        if (dtt_same_tuple_heads(list[i].tuple_heads, heads) &&
            bindings_eq(&list[i].vars, (Bindings *)b)) return true;
    return false;
}

/* An argument's type meets its parameter's: a parameter of type Atom or
 * %Undefined% accepts any argument. */
static bool dtt_types_meet(void *context, Atom *actual, Atom *formal,
                           const Bindings *bindings, Bindings *out) {
    return dtt_match_types_rule(context, actual, formal, bindings,
                                DTT_ACCEPT_ANY_ARGUMENT, out);
}

static bool dtt_has_free_type_vars(Atom *type) {
    DttAtoms free_vars = {0};
    dtt_free_type_vars(type, &free_vars);
    bool found = free_vars.len != 0u;
    dtt_atoms_free(&free_vars);
    return found;
}

static Atom *dtt_type_dependencies(Arena *arena, Atom *resolved) {
    if (!dtt_contains_binder(resolved)) return resolved;
    DttAtoms free_vars = {0};
    dtt_free_type_vars(resolved, &free_vars);
    Atom *indices = atom_expr(arena, free_vars.items, free_vars.len);
    dtt_atoms_free(&free_vars);
    return indices;
}

static HeEqualities dtt_equalities(Dtt *d) {
    return (HeEqualities){ .space = d->space, .arena = d->arena, .conversion = true,
                           .meet = dtt_types_meet, .context = d,
                           .budget = d->budget,
                           .resolve = dtt_instantiate_context_type,
                           .has_free_vars = dtt_has_free_type_vars,
                           .dependencies = dtt_type_dependencies };
}

/* The typing a call has once its arguments' types meet its parameters'. */
static void dtt_application_typed(DttCheck *c, const Bindings *b, Atom *heads) {
    Arena *a = c->d->arena;
    if (!dtt_check_tuple_heads(c->d, heads, b, NULL)) {
        dtt_typings_push(c->out, c->fn_type, DTT_ERROR,
                         dtt_tuple_type_error(a, c->atom), NULL);
        return;
    }
    Bindings vars;
    dtt_resolved_variable_types(a, b, c->typed, &vars);
    dtt_typings_push_context(c->out,
                             g_dtt_call_signatures
                                 ? dtt_apply(a, b, c->fn_type)
                                 : dtt_instantiate_context_type(a, c->ret, b),
                             DTT_APPLICATION, NULL, &vars,
                             dtt_project_tuple_heads(a, heads, b));
    bindings_free(&vars);
}

/* The call's typings: those for which every equality its arguments left
 * pending then holds. Another is an error at its argument. */
static void dtt_solve_arguments(DttCheck *c, const Bindings *b, Atom *heads) {
    if (!c->pending) {
        dtt_application_typed(c, b, heads);
        return;
    }
    Arena *a = c->d->arena;
    HeEqualities eq = dtt_equalities(c->d);
    HeWays solved = {0};
    he_solve_pending(&eq, he_pending_in_order(a, c->pending), b, 0u, &solved);
    for (uint32_t i = 0u; i < solved.len; i++) {
        const HePending *failed = solved.pending[i];
        /* A search that stopped before deciding the equalities establishes
         * nothing about them: it is reported as the limit it reached, never
         * as a mismatch at an argument. */
        if (failed == HE_PENDING_UNFINISHED)
            dtt_typings_push(c->out, c->fn_type, DTT_ERROR,
                             dtt_search_limit_error(a, c->atom), NULL);
        else if (failed)
            dtt_typings_push(c->out, c->fn_type, DTT_ERROR,
                             dtt_bad_arg_type(a, c->atom, failed->position,
                                              failed->parameter, failed->argument), NULL);
        else
            dtt_application_typed(c, &solved.bindings[i], heads);
    }
    he_ways_free(&solved);
}

static void dtt_check_args(DttCheck *c, uint32_t index, const Bindings *b,
                           Atom *heads);

/* The next argument's check, once the typing of the argument at `index` has
 * given its position's type its values: a dependent position binds its
 * variable to what the function receives (dtt_received_argument). */
static void dtt_check_next(DttCheck *c, uint32_t index, const Bindings *b,
                           Atom *heads) {
    Atom *domain = NULL;
    Atom *binder = dtt_binder(c->expected[index], &domain);
    if (!binder) {
        dtt_check_args(c, index + 1u, b, heads);
        return;
    }
    Arena *a = c->d->arena;
    uint32_t later_count = c->count - index - 1u;
    Atom **later = arena_alloc(a, sizeof(Atom *) * (later_count + 1u));
    if (!later) return;
    memcpy(later, c->expected + index + 1u, sizeof(Atom *) * later_count);
    later[later_count] = c->ret;
    DttNaming naming;
    Atom *received = dtt_received_argument(c->d, c->args[index], domain, binder,
                                           later, later_count + 1u, b, &naming);
    if (!received) return;
    Bindings next;
    bindings_init(&next);
    if (bindings_copy(&next, b) && bindings_add_var(&next, binder, received))
        dtt_check_args(c, index + 1u, &next, heads);
    bindings_free(&next);
}

/* The bindings an unchecked argument passes on: the types its typings gave
 * its variables, once for each distinct way, and the current bindings when
 * a typing gave none or the argument has no valid typing. */
static void dtt_check_unchecked(DttCheck *c, uint32_t index,
                                const DttTypings *actual, const Bindings *b,
                                Atom *heads) {
    DttContext *list = cetta_malloc(sizeof(*list) * (actual->len + 1u));
    uint32_t len = 0u;
    bool unconstrained = true;
    for (uint32_t i = 0u; i < actual->len; i++)
        if (dtt_valid(&actual->items[i])) unconstrained = false;
    for (uint32_t i = 0u; i < actual->len; i++) {
        const DttTyping *typ = &actual->items[i];
        if (!dtt_valid(typ)) continue;
        if (dtt_bindings_empty(&typ->vars) && !typ->tuple_heads) {
            unconstrained = true;
            continue;
        }
        Bindings merged;
        if (!dtt_merge(c->d, b, &typ->vars, &merged)) continue;
        Atom *joined = dtt_join_tuple_heads(c->d->arena, heads, typ->tuple_heads);
        if (bindings_has_loop(&merged) ||
            !dtt_check_tuple_heads(c->d, joined, &merged, NULL) ||
            dtt_context_listed(list, len, &merged, joined)) {
            bindings_free(&merged);
            continue;
        }
        list[len++] = (DttContext){ .vars = merged, .tuple_heads = joined };
    }
    if (unconstrained && !dtt_context_listed(list, len, b, heads)) {
        list[len].tuple_heads = heads;
        bindings_init(&list[len].vars);
        if (bindings_copy(&list[len].vars, b))
            len++;
        else
            bindings_free(&list[len].vars);
    }
    for (uint32_t i = 0u; i < len; i++)
        dtt_check_next(c, index, &list[i].vars, list[i].tuple_heads);
    for (uint32_t i = 0u; i < len; i++)
        bindings_free(&list[i].vars);
    if (!len)
        dtt_typings_push(c->out, c->fn_type, DTT_ERROR,
                         dtt_tuple_type_error(c->d->arena, c->atom), NULL);
    free(list);
}

static void dtt_check_args(DttCheck *c, uint32_t index, const Bindings *b,
                           Atom *heads) {
    Dtt *d = c->d;
    Arena *a = d->arena;
    if (!type_inference_step(d->budget, 1)) return;
    if (index == c->count) {
        dtt_solve_arguments(c, b, heads);
        return;
    }
    Atom *arg = c->args[index];
    DttTypings *actual = &c->actual[index];
    /* A dependent position binds its variable to what the function
     * receives once the argument's typing has given the position's type its
     * values (dtt_check_next). */
    Atom *expected = NULL;
    dtt_binder(c->expected[index], &expected);
    Bindings bound;
    bindings_init(&bound);
    if (!bindings_copy(&bound, b)) {
        bindings_free(&bound);
        return;
    }
    /* A meta-type asks for an atom's kind, which a variable has only once it
     * is bound: it leaves a variable argument unchecked, and the variable
     * keeps the type its other uses give it. A type variable whose value is
     * a meta-type demands that meta-type as if it were written. An
     * expression is evaluated for it rather than held, so its own type is
     * checked instead. */
    Atom *expected_now = dtt_apply(a, &bound, expected);
    Atom *held_kind = expected->kind == ATOM_VAR && arg->kind != ATOM_EXPR &&
        expected_now && dtt_is_meta_type(expected_now) ? expected_now : NULL;
    bool meta_parameter = dtt_is_atom_type(expected) ||
        atom_eq(expected, dtt_meta_type(a, arg)) ||
        (arg->kind == ATOM_VAR && dtt_is_meta_type(expected)) ||
        (held_kind && (dtt_is_atom_type(held_kind) ||
                       atom_eq(held_kind, dtt_meta_type(a, arg))));
    /* A type variable which has a value stands for it. A value Atom or
     * %Undefined% takes an argument which has a type without asking
     * anything of it, but not an ill-typed one, which is evaluated. */
    bool any_valid = false;
    for (uint32_t i = 0u; i < actual->len && !any_valid; i++)
        any_valid = dtt_valid(&actual->items[i]);
    bool wildcard_value = expected_now && any_valid &&
        (dtt_is_undefined(expected_now) || dtt_is_atom_type(expected_now));
    bool undefined_or_meta = actual->len == 0u || dtt_is_undefined(expected) ||
        meta_parameter || wildcard_value;
    if (!undefined_or_meta) {
        bool all_errors = true;
        for (uint32_t i = 0u; i < actual->len && all_errors; i++)
            all_errors = !dtt_valid(&actual->items[i]);
        if (all_errors) {
            for (uint32_t i = 0u; i < actual->len; i++)
                dtt_typings_push(c->out, actual->items[i].type, DTT_ERROR,
                                 actual->items[i].error, NULL);
            bindings_free(&bound);
            return;
        }
    }
    if (meta_parameter) {
        dtt_check_next(c, index, &bound, heads);
        bindings_free(&bound);
        return;
    }
    if (undefined_or_meta) {
        dtt_check_unchecked(c, index, actual, &bound, heads);
        bindings_free(&bound);
        return;
    }
    bool matched = false;
    for (uint32_t i = 0u; i < actual->len; i++) {
        const DttTyping *typ = &actual->items[i];
        if (!dtt_valid(typ)) continue;
        HeWays ways = {0};
        HeEqualities eq = dtt_equalities(d);
        HeLater later = { .parameters = c->expected + index + 1u,
                          .count = c->count - index - 1u, .pending = c->pending };
        HePending at = { .position = (int64_t)index + 1, .formal = expected,
                         .actual = typ->type,
                         .parameter = dtt_instantiate_context_type(a, expected, &bound),
                         .argument = dtt_instantiate_context_type(a, typ->type, &bound) };
        he_match_with_pending(&eq, &at, &bound, c->pending, &later, &ways);
        for (uint32_t w = 0u; w < ways.len; w++) {
            if (g_dtt_call_deferred && ways.pending[w] != c->pending)
                *g_dtt_call_deferred = true;
            Bindings merged;
            if (!dtt_merge(d, &ways.bindings[w], &typ->vars, &merged)) continue;
            Atom *joined = dtt_join_tuple_heads(a, heads, typ->tuple_heads);
            if (!bindings_has_loop(&merged) &&
                dtt_check_tuple_heads(d, joined, &merged, NULL)) {
                matched = true;
                const HePending *saved = c->pending;
                c->pending = ways.pending[w];
                dtt_check_next(c, index, &merged, joined);
                c->pending = saved;
            }
            bindings_free(&merged);
        }
        he_ways_free(&ways);
    }
    if (!matched) {
        for (uint32_t i = 0u; i < actual->len; i++) {
            const DttTyping *typ = &actual->items[i];
            if (!dtt_valid(typ)) continue;
            Atom *error = dtt_bad_arg_type(a, c->atom, (int64_t)index + 1,
                                           dtt_apply(a, &bound, expected),
                                           dtt_apply(a, &bound, typ->type));
            dtt_typings_push(c->out, c->fn_type, DTT_ERROR, error, NULL);
        }
    }
    bindings_free(&bound);
}

/* The typings of `from`, appended to `to`. */
static void dtt_typings_move(DttTypings *to, const DttTypings *from) {
    for (uint32_t i = 0u; i < from->len; i++) {
        const DttTyping *t = &from->items[i];
        dtt_typings_push_context(to, t->type, t->kind, t->error, &t->vars,
                                 t->tuple_heads);
    }
}

static void dtt_check_arg_types(Dtt *d, Atom *atom, Atom *fn_type,
                                Atom **expected, uint32_t nexpected, Atom *ret,
                                DttTypings *actual, const DttAtoms *typed,
                                const Bindings *b, Atom *heads, DttTypings *out) {
    uint32_t nargs = atom->expr.len - 1u;
    if (nargs != nexpected) {
        dtt_typings_push(out, fn_type, DTT_ERROR,
                         dtt_error(d->arena, atom,
                                   atom_symbol(d->arena, "IncorrectNumberOfArguments")),
                         NULL);
        return;
    }
    DttTypings found = {0};
    DttCheck c = {.d = d, .atom = atom, .fn_type = fn_type, .ret = ret,
                  .args = atom->expr.elems + 1u, .actual = actual,
                  .expected = expected, .count = nargs, .typed = typed,
                  .out = &found};
    dtt_check_args(&c, 0u, b, heads);
    dtt_typings_move(out, &found);
    dtt_typings_free(&found);
}

static void dtt_equation_types(Dtt *d, Atom *atom, Atom *pattern, Atom *body,
                               const DttTypings *equality, DttTypings *out);
static void dtt_let_types(Dtt *d, Atom *atom, Atom *pattern, Atom *value,
                          Atom *body, DttTypings *out);

/* `(let* ((p1 v1) ...) body)` is `(let p1 v1 (let ... body))`. */
static Atom *dtt_nested_lets(Arena *a, Atom *binds, Atom *body) {
    Atom *inner = body;
    for (CettaExprIndex i = binds->expr.len; i-- > 0u;) {
        Atom *bind = binds->expr.elems[i];
        if (bind->kind != ATOM_EXPR || bind->expr.len != 2u) continue;
        Atom *elems[] = {atom_symbol_id(a, g_builtin_syms.let),
                         bind->expr.elems[0], bind->expr.elems[1], inner};
        inner = atom_expr(a, elems, 4u);
    }
    return inner;
}

static void dtt_application_types(Dtt *d, Atom *atom, DttTypings *op_funcs,
                                  DttTypings *arg_types, DttTypings *out) {
    Arena *a = d->arena;
    Atom *op = atom->expr.elems[0];
    CettaExprLen len = atom->expr.len;
    if (len == 3u && atom_is_symbol_id(op, g_builtin_syms.equals)) {
        dtt_equation_types(d, atom, atom->expr.elems[1], atom->expr.elems[2],
                           op_funcs, out);
        return;
    }
    if (len == 4u && atom_is_symbol_id(op, g_builtin_syms.let)) {
        dtt_let_types(d, atom, atom->expr.elems[1], atom->expr.elems[2],
                      atom->expr.elems[3], out);
        return;
    }
    if (len == 3u && atom_is_symbol_id(op, g_builtin_syms.let_star) &&
        atom->expr.elems[1]->kind == ATOM_EXPR) {
        uint32_t start = out->len;
        dtt_atom_types(d, dtt_nested_lets(a, atom->expr.elems[1],
                                          atom->expr.elems[2]), out, true);
        dtt_keep_search_limits(out, start);
        return;
    }
    DttAtoms typed = {0};
    dtt_typed_vars(a, atom, &typed);
    for (uint32_t i = 0u; i < op_funcs->len; i++) {
        DttTyping *fn = &op_funcs->items[i];
        if (!dtt_valid(fn)) {
            dtt_typings_push(out, fn->type, DTT_ERROR, fn->error, NULL);
            continue;
        }
        Atom *type = fn->type;
        dtt_check_arg_types(d, atom, type, type->expr.elems + 1u,
                            type->expr.len - 2u, type->expr.elems[type->expr.len - 1u],
                            arg_types, &typed, &fn->vars, fn->tuple_heads, out);
    }
    /* A variable head may be bound to a function: ($f $x) is also the
     * application of $f, whose type is then an arrow from the arguments'
     * types to an unknown result. A pattern is matched rather than
     * evaluated, so it has only the tuple reading. */
    if (op->kind == ATOM_VAR && !g_dtt_patterns && !g_dtt_values) {
        bool self_applied = false;
        for (CettaExprIndex i = 1u; i < len && !self_applied; i++) {
            DttAtoms vars = {0};
            dtt_collect_vars(atom->expr.elems[i], &vars);
            self_applied = dtt_atoms_has_var(&vars, op);
            dtt_atoms_free(&vars);
        }
        /* A head with a given type is applied by that type alone. */
        Atom *given = dtt_given_type(dtt_variable_type(a, op));
        bool unknown_head = !given || given->kind == ATOM_VAR ||
            dtt_is_undefined(given) || dtt_is_atom_type(given);
        if (self_applied) {
            dtt_typings_push(out, atom_undefined_type(a), DTT_APPLICATION, NULL,
                             NULL);
        } else if (unknown_head) {
            uint32_t nargs = len - 1u;
            Atom **arrow = arena_alloc(a, sizeof(Atom *) * (nargs + 2u));
            arrow[0] = atom_symbol_id(a, g_builtin_syms.arrow);
            SymbolId arg_name = symbol_intern_cstr(g_symbols, "arg");
            for (uint32_t i = 0u; i < nargs; i++)
                arrow[i + 1u] = atom_var_with_spelling(a, arg_name, fresh_var_id());
            Atom *ret = atom_var_with_spelling(
                a, symbol_intern_cstr(g_symbols, "result"), fresh_var_id());
            arrow[nargs + 1u] = ret;
            Atom *fn_type = atom_expr(a, arrow, nargs + 2u);
            Bindings b;
            bindings_init(&b);
            Atom *head_type = dtt_variable_type(a, op);
            if (head_type && bindings_add_var(&b, head_type, fn_type))
                dtt_check_arg_types(d, atom, fn_type, arrow + 1u, nargs, ret,
                                    arg_types, &typed, &b, NULL, out);
            bindings_free(&b);
        }
    }
    dtt_atoms_free(&typed);
}

/* The context satisfying every part of one tuple typing, or NULL with
 * *failure set to the typing which stops it. */
static bool dtt_tuple_context(Dtt *d, Atom *atom, DttTyping **parts,
                              CettaExprLen len, Bindings *context,
                              Atom **heads, DttTyping *failure) {
    bindings_init(context);
    *heads = NULL;
    for (CettaExprIndex i = 0u; i < len; i++) {
        DttTyping *part = parts[i];
        if (!dtt_valid(part)) {
            *failure = *part;
            bindings_free(context);
            return false;
        }
        *heads = dtt_join_tuple_heads(d->arena, *heads, part->tuple_heads);
        if (dtt_bindings_empty(&part->vars)) continue;
        Bindings merged;
        if (!dtt_merge(d, context, &part->vars, &merged)) goto conflict;
        if (bindings_has_loop(&merged)) {
            bindings_free(&merged);
            goto conflict;
        }
        bindings_free(context);
        *context = merged;
    }
    Atom *head = parts[0]->type;
    if (!g_dtt_patterns && atom_has_vars(head))
        *heads = dtt_join_tuple_heads(d->arena, *heads, atom_expr(d->arena, &head, 1u));
    if (dtt_check_tuple_heads(d, *heads, context, NULL)) return true;
conflict:
    failure->type = atom_undefined_type(d->arena);
    failure->kind = DTT_ERROR;
    failure->error = dtt_tuple_type_error(d->arena, atom);
    bindings_free(context);
    return false;
}

typedef struct {
    Dtt *d;
    const DttTypings *typings;
    uint32_t start;
    uint32_t tuple_count;
} DttSupertypeContext;

static const DttTyping *dtt_tuple_supertype_seed(const DttSupertypeContext *c,
                                                const HeTypings *types, uint32_t index) {
    while (types->parents[index] != HE_TYPING_NO_PARENT)
        index = types->parents[index];
    return index < c->tuple_count ? &c->typings->items[c->start + index] : NULL;
}

static bool dtt_admit_supertype(void *context, const HeTypings *types,
                                uint32_t premise, const Bindings *bindings) {
    const DttSupertypeContext *c = context;
    const DttTyping *seed = dtt_tuple_supertype_seed(c, types, premise);
    return !seed || dtt_check_tuple_heads(c->d, seed->tuple_heads, bindings, NULL);
}

/* The context of an open tuple also constrains its supertypes. True when
 * the bound on derivations left them unfinished. */
static bool dtt_expression_supertypes(Dtt *d, DttTypings *out, uint32_t start,
                                       DttAtoms *prefix, DttAtoms *declared) {
    HeTypings seeds = {0};
    for (uint32_t i = 0u; i < prefix->len; i++)
        he_typings_push(&seeds, prefix->items[i], false, HE_TYPING_NO_PARENT, NULL);
    for (uint32_t i = 0u; i < declared->len; i++)
        he_typings_push(&seeds, declared->items[i], false, HE_TYPING_NO_PARENT, NULL);
    uint32_t seed_count = seeds.len;
    DttSupertypeContext context = {d, out, start, prefix->len};
    HeClosureDepth depth = {dtt_closure_bound(), false};
    he_close_supertypes_guarded(d->space, d->arena, &seeds, 0u, d->budget,
                                dtt_admit_supertype, &context, &depth);
    for (uint32_t i = seed_count; i < seeds.len; i++) {
        Atom *type = seeds.items[i].type;
        const DttTyping *seed = dtt_tuple_supertype_seed(&context, &seeds, i);
        if (seed && seed->tuple_heads) {
            Bindings vars;
            bindings_init(&vars);
            Atom *heads = seed->tuple_heads;
            if (bindings_copy(&vars, &seed->vars) && dtt_push_value(d, out, type, &vars))
                out->items[out->len - 1u].tuple_heads = heads;
            bindings_free(&vars);
        } else {
            dtt_push_value(d, out, type, NULL);
        }
    }
    he_typings_free(&seeds);
    return depth.hit;
}

/* Rust's ExpressionTypes: tuple typings, then declared types and their
 * supertypes, then the supertypes of the tuples, then applications. */
/* The expressions typed by their own rules rather than as applications of
 * their heads' types; the two must agree. */
static bool dtt_is_special_form(Atom *atom) {
    if (!atom || atom->kind != ATOM_EXPR || atom->expr.len == 0u) return false;
    Atom *op = atom->expr.elems[0];
    CettaExprLen len = atom->expr.len;
    return (len == 3u && atom_is_symbol_id(op, g_builtin_syms.equals)) ||
        (len == 4u && atom_is_symbol_id(op, g_builtin_syms.let)) ||
        (len == 3u && atom_is_symbol_id(op, g_builtin_syms.let_star) &&
         atom->expr.elems[1]->kind == ATOM_EXPR);
}

static void dtt_expression_types(Dtt *d, Atom *atom, DttTypings *out,
                                 bool undefined_if_empty) {
    Arena *a = d->arena;
    CettaExprLen len = atom->expr.len;
    uint32_t start = out->len;
    DttTypings *parts = cetta_malloc(sizeof(DttTypings) * len);
    memset(parts, 0, sizeof(DttTypings) * len);
    DttTypings op_values = {0}, op_funcs = {0};
    dtt_iter_term_types(d, atom->expr.elems[0], &parts[0]);
    for (uint32_t i = 0u; i < parts[0].len; i++) {
        DttTyping *t = &parts[0].items[i];
        dtt_head_type(d, t);
        dtt_typings_push_context(dtt_is_func(t->type) ? &op_funcs : &op_values,
                                 t->type, t->kind, t->error, &t->vars, t->tuple_heads);
    }
    /* `=`, `let` and `let*` are typed by their own rules, which type their
     * parts themselves: their arguments' ordinary types are looked up only
     * if a tuple reading needs them. */
    bool special = dtt_is_special_form(atom);
    for (CettaExprIndex i = 1u; i < len; i++)
        if (!special || op_values.len)
            dtt_iter_term_types(d, atom->expr.elems[i], &parts[i]);
    /* Each source yields its values, then the errors of an enumeration the
     * bound stopped. The product asks a source for its values lazily, one
     * at a time and in order, so it reaches such an error when it asks for
     * the value in its place; that error ends the expression's typings. */
    uint32_t *values = cetta_malloc(sizeof(uint32_t) * len);
    values[0] = dtt_values_before_limit(&op_values, 0u);
    for (CettaExprIndex i = 1u; i < len; i++)
        values[i] = dtt_values_before_limit(&parts[i], 0u);
    const DttTyping *stopped = NULL;
    /* Tuples, in the order of their Cartesian product. */
    DttAtoms prefix = {0};
    DttTyping failure = {0};
    bool failed = false;
    bool complete = true;
    for (CettaExprIndex i = 0u; i < len && complete; i++) {
        const DttTypings *source = i ? &parts[i] : &op_values;
        if (values[i] == 0u) {
            if (source->len) stopped = &source->items[0];
            complete = false;
        }
    }
    if (complete) {
        DttAtoms typed = {0};
        dtt_typed_vars(a, atom, &typed);
        uint32_t *index = cetta_malloc(sizeof(uint32_t) * len);
        memset(index, 0, sizeof(uint32_t) * len);
        DttTyping **row = cetta_malloc(sizeof(DttTyping *) * len);
        for (;;) {
            row[0] = &op_values.items[index[0]];
            for (CettaExprIndex i = 1u; i < len; i++)
                row[i] = &parts[i].items[index[i]];
            Bindings context;
            DttTyping stop = {0};
            Atom *heads;
            if (dtt_tuple_context(d, atom, row, len, &context, &heads, &stop)) {
                Atom **elems = arena_alloc(a, sizeof(Atom *) * len);
                for (CettaExprIndex i = 0u; i < len; i++)
                    elems[i] = row[i]->type;
                Atom *type = dtt_apply(a, &context, atom_expr(a, elems, len));
                Bindings vars;
                dtt_resolved_variable_types(a, &context, &typed, &vars);
                if (dtt_atoms_push(&prefix, type)) {
                    if (dtt_push_value(d, out, type, &vars))
                        out->items[out->len - 1u].tuple_heads = dtt_project_tuple_heads(a, heads, &context);
                    else
                        prefix.len--;
                }
                bindings_free(&vars);
                bindings_free(&context);
            } else if (!failed) {
                failure = stop;
                failed = true;
            }
            CettaExprIndex at = len;
            bool done = true;
            while (at-- > 0u) {
                if (++index[at] < values[at]) { done = false; break; }
                const DttTypings *source = at ? &parts[at] : &op_values;
                if (values[at] < source->len) {
                    stopped = &source->items[values[at]];
                    break;
                }
                index[at] = 0u;
            }
            if (done || stopped) break;
        }
        free(row);
        free(index);
        dtt_atoms_free(&typed);
    }
    if (stopped) {
        dtt_typings_push(out, stopped->type, DTT_ERROR, stopped->error, NULL);
        dtt_atoms_free(&prefix);
        goto finished;
    }
    /* Declared types and their supertypes. */
    DttAtoms declared = {0};
    bool unfinished = false;
    if (atom != d->rowless) {
        dtt_declared_types(d, atom, &declared);
        unfinished = dtt_close_supertypes(d, &declared, 0u);
    }
    for (uint32_t i = 0u; i < declared.len; i++)
        dtt_push_value(d, out, declared.items[i], NULL);
    /* The supertypes of the tuple typings, not seen before. */
    if (!unfinished && prefix.len && space_declares_subtypes(d->space))
        unfinished = dtt_expression_supertypes(d, out, start, &prefix, &declared);
    dtt_atoms_free(&declared);
    dtt_atoms_free(&prefix);
    if (unfinished) {
        dtt_typings_push(out, atom_undefined_type(a), DTT_ERROR,
                         dtt_search_limit_error(a, atom), NULL);
        goto finished;
    }
    /* Applications, unless some source's enumeration was left unfinished:
     * then its errors, each source's in turn. */
    uint32_t before = out->len;
    for (CettaExprIndex i = 0u; i < len; i++) {
        const DttTypings *source = i ? &parts[i] : &op_values;
        for (uint32_t k = values[i]; k < source->len; k++)
            dtt_typings_push(out, source->items[k].type, DTT_ERROR,
                             source->items[k].error, NULL);
    }
    if (out->len == before)
        dtt_application_types(d, atom, &op_funcs, parts + 1u, out);
    if (out->len == start) {
        if (failed)
            dtt_typings_push(out, failure.type, DTT_ERROR, failure.error, NULL);
        else if (undefined_if_empty)
            dtt_typings_push(out, atom_undefined_type(a), DTT_VALUE, NULL, NULL);
    }
finished:
    free(values);
    for (CettaExprIndex i = 0u; i < len; i++)
        dtt_typings_free(&parts[i]);
    free(parts);
    dtt_typings_free(&op_values);
    dtt_typings_free(&op_funcs);
}

/* Rust's iter_atom_types_internal and get_atom_types_internal. */
static void dtt_atom_types(Dtt *d, Atom *atom, DttTypings *out,
                           bool undefined_if_empty) {
    Arena *a = d->arena;
    uint32_t start = out->len;
    if (!atom || !type_inference_step(d->budget, 1)) return;
    Atom *native = get_native_handle_type(a, atom);
    if (native && !dtt_is_undefined(native)) {
        dtt_typings_push(out, native, DTT_VALUE, NULL, NULL);
        return;
    }
    switch (atom->kind) {
    case ATOM_VAR:
        break;
    case ATOM_GROUNDED: {
        DttReceivedValue *received = dtt_received(atom);
        if (received) {
            dtt_typings_push(out, atom_deep_copy(a, received->value_type),
                             DTT_VALUE, NULL, NULL);
            break;
        }
        Atom *type = get_grounded_type(a, atom);
        if (type && !dtt_is_undefined(type))
            dtt_push_value(d, out, type, NULL);
        break;
    }
    case ATOM_SYMBOL: {
        DttAtoms declared = {0};
        dtt_declared_types(d, atom, &declared);
        bool unfinished = dtt_close_supertypes(d, &declared, 0u);
        for (uint32_t i = 0u; i < declared.len; i++)
            dtt_push_value(d, out, declared.items[i], NULL);
        dtt_atoms_free(&declared);
        if (unfinished)
            dtt_typings_push(out, atom_undefined_type(a), DTT_ERROR,
                             dtt_search_limit_error(a, atom), NULL);
        break;
    }
    case ATOM_EXPR:
        if (atom->expr.len != 0u) {
            dtt_expression_types(d, atom, out, undefined_if_empty);
            return;
        }
        break;
    default:
        break;
    }
    if (out->len == start && undefined_if_empty)
        dtt_typings_push(out, atom_undefined_type(a), DTT_VALUE, NULL, NULL);
}

/* ── Equations and let ─────────────────────────────────────────────────── */

/* The types an equation's side gives its variables, each as a binding of
 * the variable's type variable, omitting those it leaves unconstrained. */
static void dtt_side_variable_types(Arena *a, const DttAtoms *vars,
                                    const DttTyping *typing, DttValues *out) {
    for (uint32_t i = 0u; i < vars->len; i++) {
        Atom *type_var = dtt_variable_type(a, vars->items[i]);
        if (!type_var) continue;
        Atom *type = dtt_apply(a, &typing->vars, type_var);
        if (!type || (type->kind == ATOM_VAR &&
                      var_id_eq(type->var_id, type_var->var_id)))
            continue;
        dtt_values_push(out, type_var, type);
    }
}

static bool dtt_bind_values(Arena *a, const DttValues *values,
                            const DttHeld *held, Bindings *out) {
    bindings_init(out);
    for (uint32_t i = 0u; i < values->len; i++) {
        Atom *value = held ? dtt_hold(a, held, values->values[i])
                           : values->values[i];
        if (!bindings_add_var(out, values->vars[i], value)) {
            bindings_free(out);
            return false;
        }
    }
    return true;
}

static void dtt_values_free(DttValues *values) {
    free(values->vars);
    free(values->values);
    *values = (DttValues){0};
}

/* For a diagnostic: the first of `type_vars` which `left` and `right` both
 * constrain to types which do not match, with those two types. */
static bool dtt_conflicting_variable_type(Dtt *d, const DttAtoms *type_vars,
                                          const Bindings *left,
                                          const Bindings *right,
                                          const Bindings *bindings,
                                          const DttHeld *held,
                                          Atom **in_left_out,
                                          Atom **in_right_out) {
    Arena *a = d->arena;
    for (uint32_t i = 0u; i < type_vars->len; i++) {
        Atom *unknown = type_vars->items[i];
        Atom *in_left = dtt_apply(a, left, unknown);
        Atom *in_right = dtt_apply(a, right, unknown);
        if (atom_eq(in_left, unknown) || atom_eq(in_right, unknown)) continue;
        Bindings m;
        Atom *l = held ? dtt_hold(a, held, in_left) : in_left;
        Atom *r = held ? dtt_hold(a, held, in_right) : in_right;
        if (dtt_match_types_conv(d, l, r, bindings, &m)) {
            bindings_free(&m);
            continue;
        }
        *in_left_out = in_left;
        *in_right_out = in_right;
        return true;
    }
    return false;
}

/* The errors among `typings`, appended to `out`. */
static void dtt_push_errors(DttTypings *out, const DttTypings *typings) {
    for (uint32_t i = 0u; typings && i < typings->len; i++)
        if (!dtt_valid(&typings->items[i]))
            dtt_typings_push(out, typings->items[i].type, DTT_ERROR,
                             typings->items[i].error, NULL);
}

/* An equation (= pattern body) is typed, with the result type of ='s
 * declaration, when the body has the pattern's type. The pattern's
 * variables and the type variables of the pattern's typing are held fixed
 * while the body is checked: the body must work for every value of them. The
 * body is checked with the types the pattern gives its variables; typed on
 * its own only where that is needed, when the pattern gives its variables no
 * types, or to show why it has no type with the types the pattern gives. */
static void dtt_equation_types(Dtt *d, Atom *atom, Atom *pattern, Atom *body,
                               const DttTypings *equality, DttTypings *out) {
    Arena *a = d->arena;
    DttTypings pattern_types = {0};
    dtt_pattern_types(d, pattern, &pattern_types);
    DttLazyBody lazy = {.body = body};
    DttGivenCache given_cache = {0};
    DttAtoms pattern_vars = {0}, body_vars = {0};
    DttAtoms body_type_vars = {0}, pattern_type_vars = {0};
    if (!dtt_any_valid(&pattern_types)) {
        dtt_push_errors(out, &pattern_types);
        dtt_push_errors(out, dtt_lazy_isolated(d, &lazy));
        goto done;
    }
    bool nested = g_dtt_typing_given, diagnosing = g_dtt_diagnosing;
    bool body_checked = false;
    int holds_result = -1;
    dtt_collect_vars(pattern, &pattern_vars);
    dtt_collect_vars(body, &body_vars);
    for (uint32_t i = 0u; i < body_vars.len; i++)
        dtt_atoms_push(&body_type_vars, dtt_variable_type(a, body_vars.items[i]));
    for (uint32_t i = 0u; i < pattern_vars.len; i++)
        dtt_atoms_push(&pattern_type_vars,
                       dtt_variable_type(a, pattern_vars.items[i]));
    /* A pattern typed only as data says how data rewrites; with variables in
     * it, it is not checked. */
    bool data_pattern = pattern_vars.len != 0u;
    for (uint32_t p = 0u; p < pattern_types.len; p++) {
        DttTyping *pattern_type = &pattern_types.items[p];
        if (!dtt_valid(pattern_type) ||
            (data_pattern && pattern_type->kind != DTT_APPLICATION))
            continue;
        DttTypings mismatches = {0};
        bool checked = false;
        DttValues variable_types = {0};
        dtt_side_variable_types(a, &pattern_vars, pattern_type, &variable_types);
        DttAtoms unknowns = {0};
        for (uint32_t i = 0u; i < pattern_vars.len; i++)
            dtt_atoms_push(&unknowns, pattern_vars.items[i]);
        {
            DttAtoms free_vars = {0};
            dtt_free_type_vars(pattern_type->type, &free_vars);
            for (uint32_t i = 0u; i < variable_types.len; i++)
                dtt_free_type_vars(variable_types.values[i], &free_vars);
            for (uint32_t i = 0u; i < free_vars.len; i++)
                if (!dtt_atoms_has_var(&pattern_type_vars, free_vars.items[i]) &&
                    !dtt_atoms_has_var(&unknowns, free_vars.items[i]))
                    dtt_atoms_push(&unknowns, free_vars.items[i]);
            dtt_atoms_free(&free_vars);
        }
        DttHeld held;
        dtt_held_init(a, &held, &unknowns);
        Atom *expected = dtt_hold(a, &held, pattern_type->type);
        Bindings fixed;
        if (!dtt_bind_values(a, &variable_types, &held, &fixed)) {
            dtt_held_free(&held);
            dtt_atoms_free(&unknowns);
            dtt_values_free(&variable_types);
            continue;
        }
        body_checked = true;
        /* A meta-typed result asks for the body's kind, as a meta-typed
         * parameter asks for its argument's. The body still runs, so it is
         * typed as any other body is, unless the declaration writes the
         * result as Atom: the call then returns the body as written, which
         * is typed on its own, as data. */
        if (dtt_is_meta_type(pattern_type->type) &&
            dtt_check_meta_type(a, body, pattern_type->type))
            checked = true;
        if (checked && dtt_is_atom_type(pattern_type->type) && holds_result < 0)
            holds_result = dtt_result_written_as_atom(d, pattern) ? 1 : 0;
        bool held_body = checked && dtt_is_atom_type(pattern_type->type) &&
            holds_result == 1;
        /* Only the variables the body uses are given types. */
        DttGiven *given = arena_alloc(a, sizeof(DttGiven) * (variable_types.len + 1u));
        uint32_t given_count = 0u;
        for (uint32_t i = 0u; given && !diagnosing && !held_body &&
                 i < variable_types.len; i++)
            if (dtt_atoms_has_var(&body_type_vars, variable_types.vars[i]))
                given[given_count++] = (DttGiven){
                    .type_var = variable_types.vars[i],
                    .type = dtt_hold(a, &held, variable_types.values[i])};
        const DttTypings *given_types = given_count
            ? dtt_body_types_given_once(d, body, given, given_count, &given_cache)
            : NULL;
        bool refuted = given_types && !dtt_any_valid(given_types);
        DttTypings no_types = {0};
        const DttTypings *here;
        if (given_types && !refuted) {
            here = given_types;
        } else if (given_types && nested) {
            /* Refuted inside another body's given typing: its errors show
             * why, and the outermost refuted body diagnoses. */
            here = &no_types;
        } else {
            const DttTypings *isolated = refuted ? dtt_lazy_diagnosed(d, &lazy)
                                                 : dtt_lazy_isolated(d, &lazy);
            if (!dtt_any_valid(isolated)) {
                dtt_push_errors(out, &pattern_types);
                dtt_push_errors(out, isolated);
                bindings_free(&fixed);
                dtt_held_free(&held);
                dtt_atoms_free(&unknowns);
                dtt_values_free(&variable_types);
                goto done;
            }
            here = isolated;
        }
        for (uint32_t q = 0u; q < here->len && !checked; q++) {
            DttTyping *body_type = &here->items[q];
            if (!dtt_valid(body_type)) continue;
            DttValues body_variable_types = {0};
            dtt_side_variable_types(a, &body_vars, body_type, &body_variable_types);
            Bindings body_context;
            if (!dtt_bind_values(a, &body_variable_types, &held, &body_context)) {
                dtt_values_free(&body_variable_types);
                continue;
            }
            Atom *actual = dtt_hold(a, &held, body_type->type);
            Bindings context;
            bool merged = dtt_merge(d, &fixed, &body_context, &context);
            bool tuple_conflict = false, fits = false;
            if (merged) {
                Bindings m;
                if (dtt_match_types_conv(d, actual, expected, &context, &m)) {
                    fits = dtt_check_tuple_heads(d, body_type->tuple_heads, &m, &held);
                    tuple_conflict = !fits;
                    bindings_free(&m);
                }
                bindings_free(&context);
            }
            if (fits) {
                /* A refuted body fits only on its own: its errors with the
                 * given types show why it does not. */
                if (!refuted) checked = true;
            } else if (tuple_conflict) {
                dtt_typings_push(&mismatches, atom_undefined_type(a), DTT_ERROR,
                                 dtt_tuple_type_error(a, atom), NULL);
            } else {
                /* Show a variable the body uses at another type than the
                 * pattern gives it, or else the two sides' types as their
                 * join resolves them, so a call's result type shows as the
                 * type it computes. */
                Atom *shown_expected = NULL, *shown = NULL;
                bool conflict = false;
                if (!merged) {
                    Bindings in_pattern, in_body, none;
                    bindings_init(&none);
                    if (dtt_bind_values(a, &variable_types, NULL, &in_pattern)) {
                        if (dtt_bind_values(a, &body_variable_types, NULL, &in_body)) {
                            conflict = dtt_conflicting_variable_type(
                                d, &body_type_vars, &in_pattern, &in_body,
                                &none, &held, &shown_expected, &shown);
                            bindings_free(&in_body);
                        }
                        bindings_free(&in_pattern);
                    }
                    bindings_free(&none);
                }
                if (!conflict) {
                    const Bindings *shown_context = &pattern_type->vars;
                    Bindings in_body, joined;
                    bool have_joined = false;
                    if (dtt_bind_values(a, &body_variable_types, NULL, &in_body)) {
                        if (dtt_merge(d, &pattern_type->vars, &in_body, &joined)) {
                            have_joined = true;
                            if (!bindings_has_loop(&joined))
                                shown_context = &joined;
                        }
                        bindings_free(&in_body);
                    }
                    shown_expected = dtt_apply(a, shown_context, pattern_type->type);
                    shown = dtt_apply(a, shown_context, body_type->type);
                    if (have_joined)
                        bindings_free(&joined);
                }
                dtt_typings_push(&mismatches, atom_undefined_type(a), DTT_ERROR,
                                 dtt_release(a, &held,
                                     dtt_bad_arg_type(a, atom, 2, shown_expected, shown)),
                                 NULL);
            }
            bindings_free(&body_context);
            dtt_values_free(&body_variable_types);
        }
        if (refuted && mismatches.len == 0u)
            for (uint32_t i = 0u; i < given_types->len; i++)
                if (!dtt_valid(&given_types->items[i]))
                    dtt_typings_push(&mismatches, atom_undefined_type(a), DTT_ERROR,
                                     dtt_release(a, &held, given_types->items[i].error),
                                     NULL);
        bindings_free(&fixed);
        dtt_held_free(&held);
        dtt_atoms_free(&unknowns);
        dtt_values_free(&variable_types);
        /* The equation is visible through every callable declaration of its
         * head: one successful overload cannot justify a failing one. */
        if (!checked || refuted) {
            for (uint32_t i = 0u; i < mismatches.len; i++)
                dtt_typings_push(out, atom_undefined_type(a), DTT_ERROR,
                                 mismatches.items[i].error, NULL);
            dtt_typings_free(&mismatches);
            goto done;
        }
        dtt_typings_free(&mismatches);
    }
    /* A body which no declaration of its head checks, such as one that
     * rewrites data, is typed on its own: its errors still show. */
    if (!body_checked && !dtt_any_valid(dtt_lazy_isolated(d, &lazy))) {
        dtt_push_errors(out, &pattern_types);
        dtt_push_errors(out, dtt_lazy_isolated(d, &lazy));
        goto done;
    }
    {
        uint32_t results = 0u;
        for (uint32_t i = 0u; i < equality->len; i++) {
            Atom *type = equality->items[i].type;
            if (!dtt_valid(&equality->items[i]) || !dtt_is_func(type)) continue;
            dtt_typings_push(out, type->expr.elems[type->expr.len - 1u],
                             DTT_APPLICATION, NULL, NULL);
            results++;
        }
        if (!results)
            dtt_typings_push(out, atom_undefined_type(a), DTT_APPLICATION, NULL,
                             NULL);
    }
done:
    dtt_atoms_free(&pattern_vars);
    dtt_atoms_free(&body_vars);
    dtt_atoms_free(&body_type_vars);
    dtt_atoms_free(&pattern_type_vars);
    dtt_given_cache_free(&given_cache);
    dtt_lazy_free(&lazy);
    dtt_typings_free(&pattern_types);
}

/* (let pattern value body) is the application of a function
 * (-> (: $x A) T) to the value: the pattern has the value's type A, and the
 * let has the body's type T. A variable pattern stands for the value in T;
 * the variables of another pattern stand for parts of the value's result,
 * and are unknown in T. The body is checked with the ground types the value
 * gives the pattern's variables; typed on its own only where the value
 * gives them none, or to show an error. */
static void dtt_let_types(Dtt *d, Atom *atom, Atom *pattern, Atom *value,
                          Atom *body, DttTypings *out) {
    Arena *a = d->arena;
    DttAtoms typed = {0};
    dtt_typed_vars(a, atom, &typed);
    DttAtoms pattern_vars = {0};
    dtt_collect_vars(pattern, &pattern_vars);
    DttValues pattern_values = {0};
    if (pattern->kind == ATOM_VAR) {
        dtt_values_push(&pattern_values, pattern, value);
    } else {
        for (uint32_t i = 0u; i < pattern_vars.len; i++)
            dtt_values_push(&pattern_values, pattern_vars.items[i],
                            atom_undefined_type(a));
    }
    DttAtoms pattern_type_vars = {0};
    for (uint32_t i = 0u; i < pattern_vars.len; i++)
        dtt_atoms_push(&pattern_type_vars, dtt_variable_type(a, pattern_vars.items[i]));
    /* The pattern's parts are unknown when the value's type is a meta-type. */
    DttValues unknown_parts = {0};
    if (pattern->kind != ATOM_VAR)
        for (uint32_t i = 0u; i < pattern_type_vars.len; i++)
            dtt_values_push(&unknown_parts, pattern_type_vars.items[i],
                            atom_undefined_type(a));
    DttAtoms body_type_vars = {0};
    {
        DttAtoms body_vars = {0};
        dtt_collect_vars(body, &body_vars);
        for (uint32_t i = 0u; i < body_vars.len; i++)
            dtt_atoms_push(&body_type_vars, dtt_variable_type(a, body_vars.items[i]));
        dtt_atoms_free(&body_vars);
    }
    DttTypings value_types = {0}, pattern_types = {0}, given_errors = {0};
    dtt_term_types(d, value, &value_types);
    dtt_pattern_types(d, pattern, &pattern_types);
    DttLazyBody lazy = {.body = body};
    DttGivenCache given_cache = {0};
    bool nested = g_dtt_typing_given, diagnosing = g_dtt_diagnosing;
    DttGiven *given = arena_alloc(a, sizeof(DttGiven) * (pattern_vars.len + 1u));
    uint32_t start = out->len;
    int64_t mismatch_index = 0;
    Atom *mismatch_expected = NULL, *mismatch_actual = NULL;
    bool tuple_conflict = false;
    for (uint32_t v = 0u; v < value_types.len; v++) {
        DttTyping *value_type = &value_types.items[v];
        if (!dtt_valid(value_type)) continue;
        /* A meta-typed value is known by its kind only, which says nothing of
         * its parts: a pattern of that kind fits it, and the pattern's
         * variables stay unknown. */
        bool by_kind = pattern->kind != ATOM_VAR && dtt_is_meta_type(value_type->type);
        bool fits_kind = dtt_is_atom_type(value_type->type) ||
            atom_eq(value_type->type, dtt_meta_type(a, pattern));
        for (uint32_t p = 0u; p < pattern_types.len; p++) {
            DttTyping *pattern_type = &pattern_types.items[p];
            if (!dtt_valid(pattern_type)) continue;
            Bindings joined, bound;
            bool ok = dtt_merge(d, &value_type->vars, &pattern_type->vars, &joined);
            if (ok && by_kind) {
                ok = fits_kind;
                if (ok)
                    bindings_move(&bound, &joined);
                else
                    bindings_free(&joined);
            } else if (ok) {
                ok = dtt_match_types_conv(d, pattern_type->type, value_type->type,
                                          &joined, &bound);
                bindings_free(&joined);
            }
            Atom *bound_heads = dtt_join_tuple_heads(a, value_type->tuple_heads,
                                                    pattern_type->tuple_heads);
            if (ok && !dtt_check_tuple_heads(d, bound_heads, &bound, NULL)) {
                bindings_free(&bound);
                ok = false;
            }
            if (!ok) {
                if (!mismatch_index) {
                    mismatch_index = 1;
                    mismatch_expected = pattern_type->type;
                    mismatch_actual = value_type->type;
                }
                continue;
            }
            /* Only the variables the body uses are given types: the ground
             * types the value gives them. A type with variables leaves them
             * to be unified with the body's uses, which share them. */
            uint32_t given_count = 0u;
            for (uint32_t i = 0u; given && !diagnosing && i < pattern_type_vars.len; i++) {
                Atom *type_var = pattern_type_vars.items[i];
                if (!type_var || !dtt_atoms_has_var(&body_type_vars, type_var)) continue;
                Atom *type = dtt_apply(a, &bound, type_var);
                if (type && !atom_has_vars(type))
                    given[given_count++] = (DttGiven){.type_var = type_var, .type = type};
            }
            const DttTypings *given_types = given_count
                ? dtt_body_types_given_once(d, body, given, given_count, &given_cache)
                : NULL;
            bool refuted = given_types && !dtt_any_valid(given_types);
            if (refuted)
                dtt_push_errors(&given_errors, given_types);
            DttTypings no_types = {0};
            const DttTypings *here =
                given_types && !refuted ? given_types
                /* Refuted inside another body's given typing: its errors
                 * show why, and the outermost refuted body diagnoses. */
                : given_types && nested ? &no_types
                : given_types ? dtt_lazy_diagnosed(d, &lazy)
                : dtt_lazy_isolated(d, &lazy);
            for (uint32_t q = 0u; q < here->len; q++) {
                const DttTyping *body_type = &here->items[q];
                if (!dtt_valid(body_type)) continue;
                Bindings merged;
                bool joined_body = dtt_merge(d, &bound, &body_type->vars, &merged);
                if (joined_body && bindings_has_loop(&merged)) {
                    bindings_free(&merged);
                    joined_body = false;
                }
                Atom *heads = joined_body
                    ? dtt_join_tuple_heads(a, bound_heads, body_type->tuple_heads) : NULL;
                if (joined_body && !dtt_check_tuple_heads(d, heads, &merged, NULL)) {
                    bindings_free(&merged);
                    joined_body = false;
                    tuple_conflict = true;
                }
                if (!joined_body) {
                    /* Report a pattern variable the body uses at another type. */
                    if (!mismatch_index) {
                        Atom *from_value = NULL, *in_body = NULL;
                        if (dtt_conflicting_variable_type(
                                d, &pattern_type_vars, &bound, &body_type->vars,
                                &bound, NULL, &from_value, &in_body)) {
                            mismatch_index = 3;
                            mismatch_expected = from_value;
                            mismatch_actual = in_body;
                        }
                        tuple_conflict |= bound_heads || body_type->tuple_heads;
                    }
                    continue;
                }
                if (refuted) {
                    bindings_free(&merged);
                    continue;
                }
                Atom *type = dtt_replace_vars(a, dtt_apply(a, &merged, body_type->type),
                                              pattern_values.vars,
                                              pattern_values.values,
                                              pattern_values.len);
                if (by_kind)
                    type = dtt_replace_vars(a, type, unknown_parts.vars,
                                            unknown_parts.values, unknown_parts.len);
                Bindings vars;
                dtt_resolved_variable_types(a, &merged, &typed, &vars);
                heads = dtt_project_tuple_heads(a, heads, &merged);
                bool seen = false;
                for (uint32_t i = start; i < out->len && !seen; i++) {
                    DttTyping *saved = &out->items[i];
                    seen = dtt_typing_same(saved, type, DTT_APPLICATION, NULL) &&
                        ((!heads && !saved->tuple_heads) ||
                         (dtt_same_tuple_heads(heads, saved->tuple_heads) &&
                          bindings_eq(&vars, &saved->vars)));
                }
                if (!seen)
                    dtt_typings_push_context(out, type, DTT_APPLICATION, NULL, &vars, heads);
                bindings_free(&vars);
                bindings_free(&merged);
            }
            bindings_free(&bound);
        }
    }
    if (out->len == start) {
        /* The body's errors: as typed on its own, or diagnosed; none when
         * refuted inside another body's given typing, whose errors show. */
        DttTypings none = {0};
        const DttTypings *body_errors =
            lazy.diagnosed_done ? &lazy.diagnosed
            : lazy.isolated_done ? &lazy.isolated
            : nested && given_errors.len ? &none
            : dtt_lazy_isolated(d, &lazy);
        DttTypings errors = {0};
        dtt_push_errors(&errors, &value_types);
        dtt_push_errors(&errors, &pattern_types);
        dtt_push_errors(&errors, body_errors);
        const DttTypings *shown = errors.len || mismatch_index ? &errors : &given_errors;
        if (mismatch_index && !shown->len) {
            dtt_typings_push(out, atom_undefined_type(a), DTT_ERROR,
                             dtt_bad_arg_type(a, atom, mismatch_index,
                                              mismatch_expected, mismatch_actual),
                             NULL);
        } else if (!mismatch_index && !shown->len && tuple_conflict) {
            dtt_typings_push(out, atom_undefined_type(a), DTT_ERROR,
                             dtt_tuple_type_error(a, atom), NULL);
        } else {
            dtt_push_errors(out, shown);
        }
        dtt_typings_free(&errors);
    }
    dtt_typings_free(&value_types);
    dtt_typings_free(&pattern_types);
    dtt_typings_free(&given_errors);
    dtt_given_cache_free(&given_cache);
    dtt_lazy_free(&lazy);
    dtt_values_free(&pattern_values);
    dtt_values_free(&unknown_parts);
    dtt_atoms_free(&pattern_type_vars);
    dtt_atoms_free(&pattern_vars);
    dtt_atoms_free(&body_type_vars);
    dtt_atoms_free(&typed);
}

/* ── Entry points ──────────────────────────────────────────────────────── */

static void dtt_query_begin(void) { g_dtt_queries++; }

static void dtt_query_end(void) {
    if (g_dtt_queries && --g_dtt_queries == 0u)
        g_dtt_var_types_len = 0u;
}

/* Rust's get_atom_types: every typing, %Undefined% when there is none. */
static void dtt_get_atom_types(Space *s, Arena *a, Atom *atom,
                               CettaTypeInferenceBudget *budget,
                               const Atom *rowless, DttTypings *out) {
    Dtt d = {.space = s, .arena = a, .budget = budget, .rowless = rowless};
    dtt_atom_types(&d, atom, out, true);
}

bool space_he_dtt_active(void) {
    return space_session_he_dtt && space_session_he_dtt();
}

/* Records the errors with which an interpreter query's enumeration was left
 * unfinished, for the check that asked it (space_he_dtt_unfinished). */
static void dtt_record_unfinished(const DttTypings *typings) {
    g_space_he_dtt_unfinished_len = 0u;
    for (uint32_t i = 0u; i < typings->len; i++) {
        if (!dtt_is_search_limit(&typings->items[i])) continue;
        if (g_space_he_dtt_unfinished_len == g_dtt_unfinished_cap) {
            uint32_t cap = g_dtt_unfinished_cap ? g_dtt_unfinished_cap * 2u : 4u;
            Atom **items = cetta_realloc(g_dtt_unfinished, sizeof(Atom *) * cap);
            if (!items) return;
            g_dtt_unfinished = items;
            g_dtt_unfinished_cap = cap;
        }
        g_dtt_unfinished[g_space_he_dtt_unfinished_len++] = typings->items[i].error;
    }
}

uint32_t space_he_dtt_set_type_depth(uint32_t depth) {
    uint32_t old = g_space_he_dtt_type_depth;
    g_space_he_dtt_type_depth = depth;
    return old;
}

bool space_he_dtt_set_exact(bool exact) {
    bool old = g_dtt_exact;
    g_dtt_exact = exact;
    return old;
}

bool space_he_dtt_set_applications(bool on) {
    bool old = g_space_he_dtt_applications;
    g_space_he_dtt_applications = on;
    return old;
}

bool space_he_dtt_is_unfinished_error(Atom *error) {
    return dtt_error_is_search_limit(error);
}

/* The errors that left the last interpreter query's enumeration unfinished,
 * in the arena: an enumeration lazily yields its types before them. */
uint32_t space_he_dtt_unfinished(Arena *a, Atom ***errors) {
    *errors = NULL;
    if (!g_space_he_dtt_unfinished_len)
        return 0u;
    *errors = arena_alloc(a, sizeof(Atom *) * g_space_he_dtt_unfinished_len);
    memcpy(*errors, g_dtt_unfinished, sizeof(Atom *) * g_space_he_dtt_unfinished_len);
    return g_space_he_dtt_unfinished_len;
}

/* The interpreter's view of an atom's types: the type of each valid typing,
 * in order, %Undefined% when it has no typing, none when every typing is an
 * error. Two typings of one type are two candidates, as HE checks each: a
 * value rejected at both is rejected twice. Without `own_rows`, the atom's
 * own type rows do not type it. The errors of an enumeration the bound left
 * unfinished, which come after its valid typings, are recorded for
 * space_he_dtt_unfinished.
 *
 * In the application view (space_he_dtt_set_applications), asked by a cast
 * of an expression value, an expression typed as an application answers its
 * application typings alone: HE checks such a value by interpreting it,
 * through its head's function types, where a type row on the expression and
 * its tuple reading give no candidate. The view holds for the asked atom,
 * not for the queries its typing makes. */
uint32_t space_he_dtt_call_types(Space *s, Arena *a, Atom *call, Atom *signature,
                                 Atom ***types,
                                 Atom ***errors, uint32_t *error_count) {
    *types = NULL;
    if (errors) *errors = NULL;
    if (error_count) *error_count = 0u;
    if (!call || call->kind != ATOM_EXPR || call->expr.len == 0u || !signature)
        return 0u;
    dtt_query_begin();
    Dtt d = {.space = s, .arena = a, .budget = NULL};
    CettaExprLen len = call->expr.len;
    DttTypings *parts = cetta_malloc(sizeof(DttTypings) * len);
    for (CettaExprLen i = 0u; i < len; i++) {
        parts[i] = (DttTypings){0};
        if (i) dtt_atom_types(&d, call->expr.elems[i], &parts[i], true);
    }
    DttTypings funcs = {0}, out = {0};
    dtt_typings_push(&funcs, signature, DTT_VALUE, NULL, NULL);
    bool saved = g_dtt_call_signatures;
    bool *saved_deferred = g_dtt_call_deferred;
    bool deferred = false;
    g_dtt_call_signatures = true;
    g_dtt_call_deferred = &deferred;
    dtt_application_types(&d, call, &funcs, parts + 1u, &out);
    g_dtt_call_signatures = saved;
    g_dtt_call_deferred = saved_deferred;
    uint32_t found = 0u;
    for (uint32_t i = 0u; i < out.len; i++) {
        if (!dtt_valid(&out.items[i])) continue;
        if (!*types) *types = cetta_malloc(sizeof(Atom *) * out.len);
        (*types)[found++] = out.items[i].type;
    }
    dtt_record_unfinished(&out);
    if (!found && deferred && errors && error_count &&
        g_space_he_dtt_unfinished_len == 0u) {
        uint32_t err_found = 0u;
        for (uint32_t i = 0u; i < out.len; i++) {
            if (dtt_valid(&out.items[i]) || !out.items[i].error ||
                dtt_error_is_search_limit(out.items[i].error))
                continue;
            if (!*errors) *errors = cetta_malloc(sizeof(Atom *) * out.len);
            if (!*errors) break;
            (*errors)[err_found++] = out.items[i].error;
        }
        *error_count = err_found;
    }
    dtt_typings_free(&out);
    dtt_typings_free(&funcs);
    for (CettaExprLen i = 0u; i < len; i++) dtt_typings_free(&parts[i]);
    free(parts);
    dtt_query_end();
    return found;
}

uint32_t space_he_dtt_valid_types(Space *s, Arena *a, Atom *atom,
                                  Atom ***out_types, bool own_rows,
                                  CettaTypeInferenceBudget *budget) {
    *out_types = NULL;
    bool view = g_space_he_dtt_applications;
    g_space_he_dtt_applications = false;
    dtt_query_begin();
    DttTypings typings = {0};
    dtt_get_atom_types(s, a, atom, budget, own_rows ? NULL : atom, &typings);
    bool applications = false;
    if (view && atom && atom->kind == ATOM_EXPR && atom->expr.len != 0u)
        for (uint32_t i = 0u; i < typings.len && !applications; i++)
            applications = dtt_valid(&typings.items[i]) &&
                typings.items[i].kind == DTT_APPLICATION;
    uint32_t count = 0u;
    for (uint32_t i = 0u; i < typings.len; i++) {
        if (!dtt_valid(&typings.items[i])) continue;
        if (applications && typings.items[i].kind != DTT_APPLICATION) continue;
        if (!*out_types)
            *out_types = cetta_malloc(sizeof(Atom *) * typings.len);
        (*out_types)[count++] = typings.items[i].type;
    }
    dtt_record_unfinished(&typings);
    dtt_typings_free(&typings);
    dtt_query_end();
    g_space_he_dtt_applications = view;
    return count;
}

/* get-type's answers: the errors of an enumeration the bound left
 * unfinished; else none when every typing is an error, else each valid
 * type in normal form. */
uint32_t space_he_dtt_get_types(Space *s, Arena *a, Atom *atom,
                                Atom ***out_types) {
    *out_types = NULL;
    dtt_query_begin();
    Dtt d = {.space = s, .arena = a, .budget = NULL};
    DttTypings typings = {0};
    bool exact = space_he_dtt_set_exact(true);
    dtt_atom_types(&d, atom, &typings, true);
    space_he_dtt_set_exact(exact);
    dtt_keep_search_limits(&typings, 0u);
    uint32_t count = 0u;
    bool unfinished = typings.len && dtt_is_search_limit(&typings.items[0]);
    for (uint32_t i = 0u; i < typings.len; i++) {
        if (!unfinished && !dtt_valid(&typings.items[i])) continue;
        if (!*out_types)
            *out_types = cetta_malloc(sizeof(Atom *) * typings.len);
        (*out_types)[count++] = unfinished ? typings.items[i].error
            : dtt_type_normal_form(&d, typings.items[i].type);
    }
    dtt_typings_free(&typings);
    dtt_query_end();
    return count;
}

/* The errors of an atom added under automatic type checking, none when it
 * is typed: a declaration's type must scope its binders, and some typing of
 * the atom must be valid. */
uint32_t space_he_dtt_check_added(Space *s, Arena *a, Atom *atom,
                                  Atom ***errors) {
    *errors = NULL;
    Atom *scope = dtt_declaration_scope_error(a, atom);
    if (scope) {
        *errors = cetta_malloc(sizeof(Atom *));
        (*errors)[0] = scope;
        return 1u;
    }
    return space_he_dtt_query_errors(s, a, atom, errors);
}

/* The errors among an atom's typings: all of them, or none when one
 * typing is valid unless `beside_valid`. */
static uint32_t dtt_query_error_typings(Space *s, Arena *a, Atom *atom,
                                        Atom ***errors, bool beside_valid) {
    *errors = NULL;
    dtt_query_begin();
    DttTypings typings = {0};
    bool exact = space_he_dtt_set_exact(true);
    dtt_get_atom_types(s, a, atom, NULL, NULL, &typings);
    space_he_dtt_set_exact(exact);
    dtt_keep_search_limits(&typings, 0u);
    bool valid = false;
    for (uint32_t i = 0u; i < typings.len && !valid; i++)
        valid = dtt_valid(&typings.items[i]);
    uint32_t count = 0u;
    if ((beside_valid || !valid) && typings.len) {
        *errors = cetta_malloc(sizeof(Atom *) * typings.len);
        for (uint32_t i = 0u; *errors && i < typings.len; i++)
            if (!dtt_valid(&typings.items[i]) && typings.items[i].error)
                (*errors)[count++] = typings.items[i].error;
    }
    dtt_typings_free(&typings);
    dtt_query_end();
    return count;
}

uint32_t space_he_dtt_query_errors(Space *s, Arena *a, Atom *atom,
                                   Atom ***errors) {
    return dtt_query_error_typings(s, a, atom, errors, false);
}

uint32_t space_he_dtt_error_typings(Space *s, Arena *a, Atom *atom,
                                    Atom ***errors) {
    return dtt_query_error_typings(s, a, atom, errors, true);
}

/* Types matched up to conversion, for the interpreter: *b is extended. A
 * type variable which has a value stands for it, and Atom or %Undefined% on
 * either side accepts the other type. */
bool space_he_dtt_match_types(Space *s, Arena *a, Atom *left, Atom *right,
                              Bindings *b) {
    dtt_query_begin();
    Dtt d = {.space = s, .arena = a, .budget = NULL};
    Bindings out;
    bool ok = dtt_match_types_rule(&d, left, right, b, DTT_ACCEPT_WILDCARD, &out);
    if (ok) {
        bindings_free(b);
        *b = out;
    }
    dtt_query_end();
    return ok;
}

Atom *space_he_dtt_received_argument(Space *s, Arena *a, Atom *argument,
                                     Atom *domain, Atom *binder, Atom **later,
                                     uint32_t later_count, const Bindings *b) {
    dtt_query_begin();
    Dtt d = {.space = s, .arena = a, .budget = NULL};
    DttNaming naming;
    Atom *received = dtt_received_argument(&d, argument, domain, binder, later,
                                           later_count, b, &naming);
    dtt_query_end();
    return received;
}

uint64_t space_he_dtt_unknowns_made(void) {
    return g_dtt_unknowns_made;
}

void space_he_dtt_opened_free(SpaceHeDttOpened *opened) {
    free(opened->ids);
    free(opened->vars);
    *opened = (SpaceHeDttOpened){0};
}

bool space_he_dtt_opened_var(const SpaceHeDttOpened *opened, const Atom *var) {
    for (uint32_t i = 0u; opened && var && var->kind == ATOM_VAR && i < opened->len; i++)
        if (var_id_eq(opened->vars[i]->var_id, var->var_id)) return true;
    return false;
}

static bool dtt_holds_unknown_since(const Atom *atom, uint64_t since) {
    DttReceivedValue *received = dtt_received(atom);
    if (received) return received->id >= since;
    if (!atom || atom->kind != ATOM_EXPR) return false;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
        if (dtt_holds_unknown_since(atom->expr.elems[i], since)) return true;
    return false;
}

/* Opens the unknown values which a call's check made, `since` counting
 * those made before it, once the check has chosen the call: each becomes a
 * fresh variable, one for all occurrences of it, which evaluating the call
 * binds to the value it has. The check held for every value of them, so no
 * value contradicts it. An unknown made earlier, such as one in a type
 * which get-type returned and the program demands, stays unknown. */
Atom *space_he_dtt_open_unknowns(Arena *a, Atom *atom, uint64_t since,
                                 SpaceHeDttOpened *opened) {
    if (!atom || !dtt_holds_unknown_since(atom, since)) return atom;
    DttReceivedValue *received = dtt_received(atom);
    if (received) {
        for (uint32_t i = 0u; i < opened->len; i++)
            if (opened->ids[i] == received->id) return opened->vars[i];
        if (opened->len == opened->cap) {
            uint32_t cap = opened->cap ? opened->cap * 2u : 4u;
            uint64_t *ids = cetta_realloc(opened->ids, sizeof(uint64_t) * cap);
            if (!ids) return atom;
            opened->ids = ids;
            Atom **vars = cetta_realloc(opened->vars, sizeof(Atom *) * cap);
            if (!vars) return atom;
            opened->vars = vars;
            opened->cap = cap;
        }
        Atom *var = atom_var_with_id(a, "value", fresh_var_id());
        opened->ids[opened->len] = received->id;
        opened->vars[opened->len++] = var;
        return var;
    }
    Atom **elems = arena_alloc(a, sizeof(Atom *) * atom->expr.len);
    if (!elems) return atom;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
        elems[i] = space_he_dtt_open_unknowns(a, atom->expr.elems[i], since, opened);
    return atom_expr(a, elems, atom->expr.len);
}

bool space_he_dtt_open_bindings(Arena *a, Bindings *env, uint64_t since,
                                SpaceHeDttOpened *opened) {
    if (g_dtt_unknowns_made == since) return true;
    BindingsIterator it = {.bindings = env};
    Binding binding;
    DttAtoms values = {0};
    VarId *ids = NULL;
    uint32_t count = 0u, cap = 0u;
    while (bindings_iterator_next(&it, &binding)) {
        Atom *value = bindings_apply_value(env, a, binding.value);
        if (!value || !dtt_holds_unknown_since(value, since)) continue;
        if (count == cap) {
            cap = cap ? cap * 2u : 4u;
            VarId *grown = cetta_realloc(ids, sizeof(VarId) * cap);
            if (!grown) { free(ids); dtt_atoms_free(&values); return false; }
            ids = grown;
        }
        ids[count++] = binding.var_id;
        dtt_atoms_push(&values, space_he_dtt_open_unknowns(a, value, since, opened));
    }
    bool ok = true;
    for (uint32_t i = 0u; i < count && ok; i++)
        ok = bindings_rewrite_value_id(env, ids[i], binding_value_from_atom(values.items[i]));
    free(ids);
    dtt_atoms_free(&values);
    return ok;
}

/* A head's type as a function type when it converts to one; NULL, with
 * the error in *error, when it converts to an ill-formed one. */
Atom *space_he_dtt_head_type(Space *s, Arena *a, Atom *type, Atom **error) {
    dtt_query_begin();
    Dtt d = {.space = s, .arena = a, .budget = NULL};
    DttTyping typing = {.type = type, .kind = DTT_VALUE};
    bindings_init(&typing.vars);
    dtt_head_type(&d, &typing);
    bindings_free(&typing.vars);
    dtt_query_end();
    *error = NULL;
    if (typing.kind != DTT_ERROR) return typing.type;
    if (!typing.error) return type;
    *error = typing.error;
    return NULL;
}

/* The interpreter's checks of values: while on, a free variable has no
 * type. Returns the previous state. */
bool space_he_dtt_value_typing(bool on) {
    bool previous = g_dtt_values;
    g_dtt_values = on;
    return previous;
}

/* Whether a type's normalization is under way: grounded operations other
 * than the pure built-ins stop it. */
bool space_he_dtt_converting(void) {
    return g_dtt_converting || g_dtt_argument_depth != 0u;
}

/* Conversion runs the space's equations and the pure built-ins: the
 * grounded operations HE's conversion admits, its minimal instructions, and
 * the library functions it defines by equations over those alone. Any
 * other operation stops the normalization, whose type is then its own
 * normal form. */
static _Thread_local bool g_dtt_conversion_blocked;

bool space_he_dtt_conversion_allows(SymbolId id) {
    static const char *const allowed[] = {
        "if-equal", "==", "+", "-", "*", "/", "%", "<", ">", "<=", ">=",
        "and", "or", "xor", "not",
        "eval", "evalc", "chain", "unify", "cons-atom", "decons-atom",
        "function", "return", "collapse-bind", "superpose-bind", "metta",
        "context-space",
        "assertEqual", "assertEqualMsg", "atom-subst", "car-atom", "cdr-atom",
        "case", "collapse", "collect", "empty", "eq:class", "eq:norm",
        "eq:same", "filter-atom", "first-from-pair", "foldl-atom",
        "for-each-in-atom", "get-metatype", "id", "if", "if-decons-expr",
        "if-error", "let", "let*", "map-atom", "match-type-or", "match-types",
        "noeval", "nop", "noreduce-eq", "once", "quote", "reify",
        "return-on-error", "sealed", "select", "size-atom", "switch",
        "switch-internal", "switch-minimal", "undefined-doc-function-type",
        "undefined-to-variables", "unquote",
        /* Type syntax, which HE's evaluator leaves as written. */
        "->", ":", ":<",
    };
    const char *name = symbol_bytes(g_symbols, id);
    if (!name) return false;
    for (size_t i = 0u; i < sizeof allowed / sizeof allowed[0]; i++)
        if (strcmp(name, allowed[i]) == 0) return true;
    return false;
}

void space_he_dtt_conversion_block(void) { g_dtt_conversion_blocked = true; }

bool space_he_dtt_conversion_take_blocked(void) {
    bool blocked = g_dtt_conversion_blocked;
    g_dtt_conversion_blocked = false;
    return blocked;
}

/* A type's normal form, for the interpreter's checks. */
Atom *space_he_dtt_normal_form(Space *s, Arena *a, Atom *type) {
    dtt_query_begin();
    Dtt d = {.space = s, .arena = a, .budget = NULL};
    Atom *normal = dtt_type_normal_form(&d, type);
    dtt_query_end();
    return normal;
}

bool space_he_convert_types(Space *s, Arena *a, Atom **left, Atom **right,
                            const Bindings *bindings) {
    if (!space_session_he_type_conversion ||
        !space_session_he_type_conversion() || g_dtt_converting ||
        !*left || !*right ||
        (!dtt_is_reducible(*left) && (*left)->kind != ATOM_VAR &&
         !dtt_is_reducible(*right) && (*right)->kind != ATOM_VAR))
        return false;
    Atom *l = bindings ? bindings_apply_if_vars(bindings, a, *left) : *left;
    Atom *r = bindings ? bindings_apply_if_vars(bindings, a, *right) : *right;
    if (!l || !r) return false;
    /* A type in which no call computes is its own normal form. */
    bool every = space_he_dtt_active();
    bool left_computes = every || he_type_may_compute(s, l, false);
    bool right_computes = every || he_type_may_compute(s, r, false);
    if (!left_computes && !right_computes) return false;
    TypeInferenceMemo around = type_inference_set_aside();
    dtt_query_begin();
    Dtt d = {.space = s, .arena = a, .budget = NULL};
    if (left_computes) l = dtt_type_normal_form(&d, l);
    if (right_computes) r = dtt_type_normal_form(&d, r);
    dtt_query_end();
    type_inference_resume(around);
    if (atom_eq(l, *left) && atom_eq(r, *right)) return false;
    *left = l;
    *right = r;
    return true;
}
