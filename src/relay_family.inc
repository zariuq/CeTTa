/* Parameterized strictly positive families. A constructor telescope
 * repeats the family's parameter prefix, then binds fields. Recursive
 * positions are determined from the syntax of the fields, never supplied
 * by an alleged recursor. */

/* Record the recursive paths before opening any parameters. A later
 * substitution may introduce an occurrence of the family in ordinary
 * data; that occurrence must never become a recursive call. NULL is a
 * nonrecursive position, not a delayed positivity test. */
typedef struct FieldPlan {
    enum { CHILD, CHILDREN_AT, CHILDREN_PAIR } shape;
    const struct FieldPlan *left, *right;
} FieldPlan;

typedef struct {
    Atom *name, *type;
    unsigned arity;
    const FieldPlan **fields;
} Constructor;

typedef struct Family {
    Atom *name, *type;
    unsigned parameters, arity;
    int64_t universe;
    bool natural;
    Requirements needs;
    unsigned size;
    Constructor *constructors;
    Defined *prior_constants;
    struct Family *base;
    unsigned level_parameter;
    struct Family *older;
} Family;

static Atom *operator_name(Atom *x) {
    return x && x->kind == ATOM_EXPR && x->expr.len ? arg(x, 0) : x;
}

static unsigned inputs(Atom *x) {
    if (!x || x->kind != ATOM_EXPR) return 0;
    if (x->expr.len < 2 || x->expr.len > UINT32_MAX) return UINT32_MAX;
    return (unsigned)x->expr.len - 1;
}

static bool free_domain(const Atom *x, void *name) {
    return atom_eq((Atom *)x, name);
}

static bool free_of(Atom *x, Atom *name) {
    bool complete = false;
    return !atom_graph_any_checked(x, free_domain, NULL, name, SIZE_MAX, &complete) && complete;
}

static Family *family(Typing *c, Atom *name) {
    for (Family *f = c->families; f; f = f->older)
        if (atom_eq(f->name, name)) return f;
    return NULL;
}

static Constructor *constructor(Family *f, Atom *name) {
    for (unsigned i = 0; i < f->size; ++i)
        if (atom_eq(f->constructors[i].name, name)) return &f->constructors[i];
    return NULL;
}

static bool available(Typing *c, Atom *name) {
    static const char *reserved[] = {"Pi", "Sigma", "Lam", "Pair", "App", "Ann", "Id", "Refl",
        "Fst", "Snd", "J", "IndG", "Ref", "Definition", "Opaque", "idx", "Sort", "Number", "String", "Bool", "Unit",
        "Code", "quote", "CodeApp", "Unquote", "fn", "Closure", "ctx", "Contextual",
        "Params", "Indices", "Cases", "Case", "Inductive", "Constructors"};
    if (!name || name->kind != ATOM_SYMBOL) return false;
    for (size_t i = 0; i < sizeof reserved / sizeof *reserved; ++i)
        if (is(name, reserved[i])) return false;
    for (Defined *it = c->constants; it; it = it->older)
        if (atom_eq(it->name, name)) return false;
    for (Family *f = c->families; f; f = f->older)
        if (atom_eq(f->name, name) || constructor(f, name)) return false;
    return true;
}

/* The result of applying the declaration's type to exactly its spine. */
static Atom *apply_spine(Typing *c, const Local *ctx, Atom *type, Atom *x, unsigned arity,
                         RelayCheckCursor *task) {
    if (inputs(x) != arity) return reject(c, "arity");
    return declared_spine(c, ctx, type, x, NULL, arity, task);
}

static Family *instance_at(Typing *, const Local *, Family *, Atom *);

static Atom *declared_type(Typing *c, const Local *ctx, Atom *x, RelayCheckCursor *task) {
    Atom *head = operator_name(x);
    Family *indexed = family(c, head);
    if (indexed) {
        require_levels(c, indexed->needs);
        Family *at = instance_at(c, ctx, indexed, x);
        return at ? apply_spine(c, ctx, at->type, x, at->arity, task) : NULL;
    }
    for (Family *f = c->families; f; f = f->older) {
        Constructor *k = constructor(f, head);
        if (k) {
            require_levels(c, f->needs);
            Family *at = instance_at(c, ctx, f, x);
            if (!at) return NULL;
            Constructor *row = &at->constructors[k - f->constructors];
            return apply_spine(c, ctx, row->type, x, row->arity, task);
        }
    }
    return outside(c, "unknown");
}

/* Parameters have to be the original variables even under additional
 * fields. The indices may vary but may not contain the family being built. */
static bool uniform(Family *f, Atom *target, unsigned depth) {
    if (!atom_eq(operator_name(target), f->name) ||
        inputs(target) != f->arity || depth < f->parameters) return false;
    for (unsigned i = 0; i < f->parameters; ++i) {
        Atom *param = arg(target, i + 1);
        if (!variable(param) || natural(arg(param, 1)) != (int64_t)(depth - i - 1)) return false;
    }
    for (unsigned i = f->parameters; i < f->arity; ++i)
        if (!free_of(arg(target, i + 1), f->name)) return false;
    return true;
}

static bool field_shape(Typing *c, Family *f, Atom *domain, unsigned depth, const FieldPlan **out) {
    static const FieldPlan direct = {CHILD, NULL, NULL};
    *out = NULL;
    if (!domain || !spend(c)) return false;
    if (free_of(domain, f->name)) return true;
    if (form(domain, "Pi", 2) || form(domain, "Sigma", 2)) {
        if (depth == UINT32_MAX) return false;
        bool function = form(domain, "Pi", 2);
        if (function && !free_of(arg(domain, 1), f->name)) {
            reject(c, "negative-occurrence");
            return false;
        }
        FieldPlan *field = arena_alloc(c->retained, sizeof *field);
        if (!field) return false;
        *field = (FieldPlan){function ? CHILDREN_AT : CHILDREN_PAIR, NULL, NULL};
        if (!function && !field_shape(c, f, arg(domain, 1), depth, &field->left)) return false;
        if (!field_shape(c, f, arg(domain, 2), depth + 1, &field->right)) return false;
        if (!field->left && !field->right) return false;
        *out = field;
        return true;
    }
    if (!uniform(f, domain, depth)) {
        if (atom_eq(operator_name(domain), f->name)) reject(c, "nonuniform-recursion");
        else outside(c, "nested-recursion");
        return false;
    }
    *out = &direct;
    return true;
}

static unsigned binders(Atom *type) {
    unsigned count = 0;
    for (; form(type, "Pi", 2) && count != UINT32_MAX; type = arg(type, 2)) ++count;
    return count;
}

static bool check_constructor(Typing *c, Family *f, Constructor *k, Atom *type) {
    Atom *tail = k->type = type;
    k->arity = binders(tail);
    if (k->arity == UINT32_MAX || k->arity < f->parameters) {
        reject(c, "constructor-parameters");
        return false;
    }
    if (k->arity) {
        k->fields = arena_alloc(c->retained, (size_t)k->arity * sizeof *k->fields);
        if (!k->fields) return false;
    }
    const Local *ctx = NULL;
    Atom *params = f->type;
    bool after_child = false;
    for (unsigned j = 0; j < k->arity; ++j) {
        Atom *domain = arg(tail, 1);
        if (j < f->parameters) {
            if (!atom_eq(domain, arg(params, 1))) {
                reject(c, "constructor-parameters");
                return false;
            }
            params = arg(params, 2);
            k->fields[j] = NULL;
        } else {
            if (!field_shape(c, f, domain, j, &k->fields[j])) return false;
            /* The initial data telescope may depend on earlier fields.
             * After a recursive child the level calculation currently
             * covers direct children and independent fields only. */
            const FieldPlan *field = k->fields[j];
            if (!f->arity && (field ? field->shape != CHILD :
                    after_child && !abt_scope_check(c->signature, 0, domain)))
                require_extension(c, "inductive-family");
            if (field) after_child = true;
            int64_t u = level(c, ctx, domain);
            if (u < 0) return false;
            if (u > f->universe) {
                reject(c, "large-field");
                return false;
            }
        }
        Local *inner = arena_alloc(c->arena, sizeof *inner);
        if (!inner) return false;
        *inner = (Local){domain, ctx};
        ctx = inner;
        tail = arg(tail, 2);
    }
    if (!uniform(f, tail, k->arity)) {
        reject(c, "constructor-result");
        return false;
    }
    return level(c, ctx, tail) >= 0;
}

/* Only retry a failed reading. Discard its level demands, but charge
 * the original check and the search. No temporary slot can enter a
 * family, and the proposed type still has to pass the entire check. */
static Atom *reread_domain(Typing *c, Atom *written, Requirements before) {
    if (!c->result.reason || c->episode->completion != CETTA_EVAL_COMPLETE) return NULL;
    Typing trial = *c;
    trial.result = (RelayJudgment){.steps = c->result.steps};
    trial.memo = NULL;
    trial.obligations = NULL;
    Atom *type = fill(&trial, NULL, written, NULL);
    c->result.steps = trial.result.steps;
    if (c->episode->completion != CETTA_EVAL_COMPLETE) {
        c->result = trial.result;
        return stop(c, CETTA_NIK_OUTCOME_INCOMPLETE, "bounded");
    }
    if (!type || trial.result.reason || trial.obligations || atom_has_vars(type) ||
        atom_eq(type, written)) return NULL;
    c->result = trial.result;
    c->needs = before;
    return c->retained == c->arena ? type : atom_deep_copy(c->retained, type);
}

/* Admit the kind before the constructors. In the constructor pass only
 * the family itself is visible; no constructor may manufacture the type
 * that would authorize its own declaration. */
static bool admit(Typing *c, const RelayDeclaration *d, bool read) {
    Atom *spec = d->spec;
    if (!available(c, d->name) || !form(spec, "Inductive", 3) || atom_has_vars(spec)) {
        reject(c, "family-declaration");
        return false;
    }
    int64_t p = natural(arg(spec, 1));
    Atom *kind = arg(spec, 2), *specs = arg(spec, 3);
    unsigned arity = binders(kind);
    if (p < 0 || p > arity || arity == UINT32_MAX || specs->kind != ATOM_EXPR ||
        !specs->expr.len || specs->expr.len > UINT32_MAX || !is(arg(specs, 0), "Constructors")) {
        reject(c, "family-parameters");
        return false;
    }
    Atom *end = kind;
    for (unsigned i = 0; i < arity; ++i) end = arg(end, 2);
    if (!form(end, "Sort", 1) || natural(arg(end, 1)) < 0 || !free_of(kind, d->name)) {
        reject(c, "family-kind");
        return false;
    }
    /* A declaration inherits the demands of its fields, even if a
     * later question uses only a different constructor of the family. */
    c->needs = (Requirements){0};
    if (arity) require_extension(c, "inductive-family");
    Requirements before = c->needs;
    if (level(c, NULL, kind) < 0) {
        if (!read || !(kind = reread_domain(c, kind, before))) return false;
        if (!free_of(kind, d->name)) {
            reject(c, "family-kind");
            return false;
        }
        if (level(c, NULL, kind) < 0) return false;
    }
    Family *f = arena_alloc(c->retained, sizeof *f);
    if (!f) return false;
    *f = (Family){.name = d->name, .type = kind, .parameters = (unsigned)p,
                  .arity = arity, .universe = natural(arg(end, 1)), .older = c->families,
                  .prior_constants = c->constants};
    unsigned size = (unsigned)specs->expr.len - 1;
    if (size) {
        f->constructors = arena_alloc(c->retained, size * sizeof *f->constructors);
        if (!f->constructors) return false;
    }
    c->families = f;
    for (unsigned i = 0; i < size; ++i) {
        Constructor *k = &f->constructors[i];
        Atom *decl = arg(specs, i + 1);
        if (inputs(decl) != 1 || !available(c, arg(decl, 0))) {
            reject(c, "constructor-name");
            return false;
        }
        k->name = arg(decl, 0);
        before = c->needs;
        Atom *type = arg(decl, 1);
        if (!check_constructor(c, f, k, type)) {
            if (!read || !(type = reread_domain(c, type, before)) ||
                !check_constructor(c, f, k, type)) return false;
        }
        for (unsigned j = 0; j < i; ++j) {
            if (atom_eq(k->name, f->constructors[j].name)) {
                reject(c, "duplicate-constructor");
                return false;
            }
        }
    }
    f->size = size;
    f->needs = c->needs;
    if (!arity && !f->universe && size == 2 && is(f->name, "Nat") &&
        is(f->constructors[0].name, "zero") && is(f->constructors[0].type, "Nat") &&
        is(f->constructors[1].name, "succ")) {
        Atom *pi = f->constructors[1].type;
        f->natural = form(pi, "Pi", 2) && is(arg(pi, 1), "Nat") && is(arg(pi, 2), "Nat");
    }
    return true;
}

/* A level scheme is an instruction to propose a new telescope. The
 * original fixed instance stays visible to earlier declaration prefixes. */
static bool admit_levels(Typing *c, Atom *subject, Atom *spec) {
    Family *base = form(subject, "Levels", 1) ? family(c, arg(subject, 1)) : NULL;
    int64_t slot = form(spec, "FromParameter", 1) ? natural(arg(spec, 1)) : -1;
    if (!base || base->base || slot < 0 || slot >= base->parameters) {
        reject(c, "level-parameter");
        return false;
    }
    Atom *pi = base->type;
    for (int64_t i = 0; i < slot; ++i) pi = arg(pi, 2);
    Atom *type = arg(pi, 1);
    if (!form(type, "Sort", 1) || natural(arg(type, 1)) != base->universe) {
        reject(c, "level-domain");
        return false;
    }
    Family *scheme = arena_alloc(c->retained, sizeof *scheme);
    if (!scheme) return false;
    *scheme = *base;
    scheme->older = c->families;
    scheme->base = base;
    scheme->level_parameter = (unsigned)slot;
    c->families = scheme;
    return true;
}

/* Vary just the designated parameter domain and the family's result
 * sort. Every other domain, including stored types, keeps its meaning. */
static Atom *at_level(Typing *c, Atom *type, unsigned slot, unsigned depth, Atom *universe,
                      bool kind) {
    if (!spend(c)) return NULL;
    if (!form(type, "Pi", 2)) return kind ? universe : type;
    Atom *domain = depth == slot ? universe : arg(type, 1);
    Atom *body = !kind && depth == slot ? arg(type, 2) :
        at_level(c, arg(type, 2), slot, depth + 1, universe, kind);
    return two(c, "Pi", domain, body);
}

static Family *instance_at(Typing *c, const Local *ctx, Family *f, Atom *args) {
    if (!f || !f->base || args->kind != ATOM_EXPR || args->expr.len <= f->level_parameter + 1)
        return f;
    int64_t u = level(c, ctx, arg(args, f->level_parameter + 1));
    if (u < 0) return NULL;
    if (u <= f->universe) return f;
    Atom *universe = sort(c, u);
    Atom *kind = at_level(c, f->type, f->level_parameter, 0, universe, true);
    size_t n = (size_t)f->size + 1;
    Atom **ctors = arena_alloc(c->arena, n * sizeof *ctors);
    if (!kind || !ctors || !(ctors[0] = sym(c, "Constructors"))) return NULL;
    for (unsigned i = 0; i < f->size; ++i) {
        Constructor *k = &f->constructors[i];
        Atom *type = at_level(c, k->type, f->level_parameter, 0, universe, false);
        if (!type || !(ctors[i+1] = atom_expr2(c->arena, k->name, type))) return NULL;
    }
    Atom *spec = three(c, "Inductive", atom_int(c->arena, f->parameters), kind,
                       atom_expr(c->arena, ctors, n));
    if (!spec) return NULL;
    Typing trial = *c;
    trial.families = f->base->older;
    trial.constants = f->base->prior_constants;
    trial.retained = c->arena;
    bool admitted = admit(&trial, &(RelayDeclaration){.name = f->name, .spec = spec}, false);
    c->result = trial.result;
    return admitted ? trial.families : NULL;
}

/* A dependent fold is specified by a motive over the indices and the
 * scrutinee. Its methods receive the constructor fields in telescope
 * order, followed by one hypothesis per recursive position. */
static Atom *local_index(Typing *c, unsigned index) {
    return one(c, "idx", atom_int(c->arena, index));
}

static Atom *head_spine(Typing *c, Atom *name, Atom *prefix, unsigned slots) {
    CettaExprLen n = prefix->expr.len + slots;
    if (n == 1) return name;
    if (n > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **xs = arena_alloc(c->arena, n * sizeof *xs);
    if (!xs) return NULL;
    xs[0] = name;
    for (CettaExprIndex i = 1; i < prefix->expr.len; ++i) {
        xs[i] = weaken(c, prefix->expr.elems[i], slots);
        if (!xs[i]) return NULL;
    }
    for (unsigned i = 0; i < slots; ++i) {
        xs[n - i - 1] = local_index(c, i);
        if (!xs[n - i - 1]) return NULL;
    }
    return atom_expr(c->arena, xs, n);
}

static Atom *motive_at(Typing *c, Family *f, Atom *motive, Atom *target, Atom *value) {
    if (!target || !value) return NULL;
    for (unsigned i = f->parameters; i < f->arity; ++i)
        motive = two(c, "App", motive, arg(target, i + 1));
    return two(c, "App", motive, value);
}

typedef enum { NEED_TYPE, MAKE_CALL } FieldUse;

/* The case domain and its argument follow the same path. A function
 * binds a fresh argument. A dependent pair substitutes the first
 * projection in the second type. Ordinary fields contribute no ih;
 * when both components recurse the two results are paired. */
static Atom *under_field(Typing *c, Family *f, const FieldPlan *field, Atom *type, Atom *v,
                         FieldUse use, Atom *source, unsigned depth) {
    if (!field || !type || !v || !source || !spend(c)) return NULL;
    if (field->shape == CHILDREN_AT) {
        if (!form(type, "Pi", 2) || depth == UINT32_MAX) return NULL;
        Atom *at = two(c, "App", weaken(c, v, 1), local_index(c, 0));
        Atom *next = under_field(c, f, field->right, arg(type, 2), at, use, source, depth + 1);
        return two(c, use == NEED_TYPE ? "Pi" : "Lam", arg(type, 1), next);
    }
    if (field->shape == CHILDREN_PAIR) {
        if (!form(type, "Sigma", 2)) return NULL;
        Atom *first = one(c, "Fst", v);
        if (!first) return NULL;
        Atom *left = NULL;
        if (field->left) {
            left = under_field(c, f, field->left, arg(type, 1), first, use, source, depth);
            if (!left || !field->right) return left;
        }
        Atom *domain = open_body(c, arg(type, 2), first);
        Atom *right = under_field(c, f, field->right, domain, one(c, "Snd", v), use, source, depth);
        if (!left || !right) return right;
        return use == NEED_TYPE ? two(c, "Sigma", left, weaken(c, right, 1))
                                : two(c, "Pair", left, right);
    }
    if (!atom_eq(operator_name(type), f->name) || inputs(type) != f->arity)
        return reject(c, "recursive-field");
    if (use == NEED_TYPE) return motive_at(c, f, weaken(c, source, depth), type, v);

    Atom *e = source;
    CettaExprLen count = (CettaExprLen)f->arity - f->parameters + 1;
    Atom **xs = arena_alloc(c->arena, count * sizeof *xs);
    if (!xs) return NULL;
    xs[0] = sym(c, "Indices");
    if (!xs[0]) return NULL;
    for (unsigned i = f->parameters; i < f->arity; ++i)
        xs[i + 1 - f->parameters] = arg(type, i + 1);
    Atom *fields[] = {arg(e, 0), f->name, weaken(c, arg(e, 2), depth),
        weaken(c, arg(e, 3), depth), weaken(c, arg(e, 4), depth),
        atom_expr(c->arena, xs, count), v};
    for (unsigned i = 2; i < 6; ++i) if (!fields[i]) return NULL;
    return atom_expr(c->arena, fields, 7);
}

static Atom *method_type(Typing *c, Family *f, Constructor *k, Atom *params, Atom *motive) {
    Atom *tail = k->type;
    for (unsigned i = 0; i < f->parameters; ++i) {
        tail = open_body(c, arg(tail, 2), arg(params, i + 1));
        if (!tail) return NULL;
    }
    unsigned n = k->arity - f->parameters;
    Atom **fields = n ? arena_alloc(c->arena, n * sizeof *fields) : NULL;
    if (n && !fields) return NULL;
    for (unsigned i = 0; i < n; ++i) {
        fields[i] = arg(tail, 1);
        tail = arg(tail, 2);
    }
    Atom *lifted = weaken(c, motive, n);
    Atom *conclusion = head_spine(c, k->name, params, n);
    Atom *out = motive_at(c, f, lifted, tail, conclusion);
    for (unsigned i = n; out && i; --i) {
        if (!k->fields[f->parameters + i - 1]) continue;
        Atom *domain = weaken(c, fields[i - 1], n - i + 1);
        Atom *ih = under_field(c, f, k->fields[f->parameters + i - 1], domain,
                               local_index(c, n - i), NEED_TYPE, lifted, 0);
        out = two(c, "Pi", ih, weaken(c, out, 1));
    }
    for (unsigned i = n; out && i; --i)
        out = two(c, "Pi", fields[i - 1], out);
    return out;
}

static Atom *method_at(Atom *cases, Atom *name, CettaExprIndex *slot) {
    Atom *found = NULL;
    for (CettaExprIndex i = 1; i < cases->expr.len; ++i) {
        Atom *arm = cases->expr.elems[i];
        if (!form(arm, "Case", 2)) return NULL;
        if (!atom_eq(arg(arm, 1), name)) continue;
        if (found) return NULL;
        found = arg(arm, 2);
        if (slot) *slot = i;
    }
    return found;
}

static Atom *at_indices(Typing *c, Atom *general, unsigned n, Atom *indices) {
    Atom *target = general;
    for (unsigned i = n; i && target; --i) {
        Atom *index = weaken(c, arg(indices, i), i - 1);
        target = open_body(c, target, index);
    }
    return target;
}

/* The reader and the checker use the same instantiated domains.
 * The reader retains the order of the written cases. Its result has
 * to pass the entire ordinary judgment before it can be used. */
static Atom *elimination(Typing *c, const Local *ctx, Atom *e, bool reading) {
    Family *f = family(c, arg(e, 1));
    if (!f) return outside(c, "unknown-family");
    require_levels(c, f->needs);
    unsigned n = f->arity - f->parameters;
    Atom *params = arg(e, 2), *motive = arg(e, 3), *cases = arg(e, 4);
    Atom *indices = arg(e, 5), *scrutinee = arg(e, 6);
    if (!form(params, "Params", f->parameters) || !form(indices, "Indices", n) ||
        !form(cases, "Cases", f->size)) return reject(c, "eliminator-shape");
    if (reading && f->parameters) {
        Atom *pi = f->type;
        Atom **items = arena_alloc(c->arena, params->expr.len * sizeof *items);
        if (!items) return NULL;
        items[0] = arg(params, 0);
        for (unsigned i = 1; i <= f->parameters; ++i) {
            items[i] = fill(c, ctx, arg(params, i), arg(pi, 1));
            pi = open_body(c, arg(pi, 2), items[i]);
            if (!pi) return NULL;
        }
        params = atom_expr(c->arena, items, params->expr.len);
        if (!params) return NULL;
    }
    f = instance_at(c, ctx, f, params);
    if (!f) return NULL;
    Atom *tail = f->type;
    for (unsigned i = 0; i < f->parameters; ++i) {
        Atom *param = arg(params, i + 1);
        if (!check(c, ctx, param, arg(tail, 1))) return NULL;
        tail = open_body(c, arg(tail, 2), param);
        if (!tail) return NULL;
    }
    Atom *general = head_spine(c, f->name, params, n);
    int64_t result;
    if (reading) motive = fill_motive(c, ctx, n, tail, general, motive);
    if (!motive_ok(c, ctx, n, tail, general, motive, "motive-index", &result)) return NULL;
    require_levels(c, (Requirements){.recursion = result});
    Atom **arms = NULL;
    if (reading) {
        arms = arena_alloc(c->arena, cases->expr.len * sizeof *arms);
        if (!arms) return NULL;
        arms[0] = arg(cases, 0);
    }
    for (unsigned i = 0; i < f->size; ++i) {
        Constructor *k = &f->constructors[i];
        CettaExprIndex slot = 0;
        Atom *body = method_at(cases, k->name, &slot);
        if (!body) return reject(c, "coverage");
        Atom *expected = method_type(c, f, k, params, motive);
        if (reading) {
            Atom *type = type_shape(c, expected);
            Atom *proposal = type ? fill(c, ctx, body, type) : NULL;
            arms[slot] = two(c, "Case", k->name, proposal);
            if (!arms[slot]) return NULL;
        } else if (!check(c, ctx, body, expected)) return NULL;
    }
    Atom **values = NULL;
    if (reading) {
        values = arena_alloc(c->arena, indices->expr.len * sizeof *values);
        if (!values) return NULL;
        values[0] = arg(indices, 0);
    }
    for (unsigned i = 1; i <= n; ++i) {
        Atom *input = arg(indices, i);
        if (reading) values[i] = input = fill(c, ctx, input, arg(tail, 1));
        else if (!check(c, ctx, input, arg(tail, 1))) return NULL;
        tail = open_body(c, arg(tail, 2), input);
        if (!tail) return NULL;
    }
    if (reading) {
        cases = atom_expr(c->arena, arms, cases->expr.len);
        indices = atom_expr(c->arena, values, indices->expr.len);
        if (!cases || !indices) return NULL;
    }
    Atom *target = at_indices(c, general, n, indices);
    if (reading) {
        Atom *value = target ? fill(c, ctx, scrutinee, target) : NULL;
        Atom *parts[] = {arg(e, 0), f->name, params, motive, cases, indices, value};
        return value ? atom_expr(c->arena, parts, 7) : NULL;
    }
    if (!target || !check(c, ctx, scrutinee, target)) return NULL;
    return motive_at(c, f, motive, target, scrutinee);
}



/* Only reached for a previously typed spine. A neutral scrutinee is a
 * normal form, not a missing constructor and not a failed match. */
static Atom *unroll(Typing *, Atom *);

static Atom *iota(Typing *c, Atom *e, Atom *value, bool residual) {
    Family *f = family(c, arg(e, 1));
    Constructor *k = f ? constructor(f, operator_name(value)) : NULL;
    if (!k || inputs(value) != k->arity) return e;
    Atom *result = method_at(arg(e, 4), k->name, NULL);
    if (!result) return reject(c, "coverage");
    if (residual) {
        /* No enclosing Case is left to tell the checker the domain of
         * a bare lambda. Retain the method's exact telescope. */
        Atom *t = method_type(c, f, k, arg(e, 2), arg(e, 3));
        result = two(c, "Ann", normal(c, t), result);
    }
    for (unsigned i = f->parameters; i < k->arity; ++i)
        result = two(c, "App", result, arg(value, i + 1));
    Atom *type = k->type;
    for (unsigned i = 0; i < k->arity; ++i) {
        Atom *v = arg(value, i + 1);
        if (k->fields[i]) {
            Atom *child = under_field(c, f, k->fields[i], arg(type, 1), v, MAKE_CALL, e, 0);
            if (residual) child = unroll(c, child);
            result = two(c, "App", result, child);
        }
        type = open_body(c, arg(type, 2), v);
        if (!type || !result) return NULL;
    }
    return result;
}

/* Stop on a neutral or computed discriminant. In particular do not
 * invent arguments to discover what a function-valued field returns. */
static Atom *unroll(Typing *c, Atom *x) {
    if (!x || !spend(c)) return NULL;
    if (form(x, "Lam", 2)) {
        Atom *body = unroll(c, arg(x, 2));
        return body == arg(x, 2) ? x : two(c, "Lam", arg(x, 1), body);
    }
    return form(x, "IndG", 6) ? iota(c, x, arg(x, 6), true) : x;
}

/* This readout is constructed from admitted declarations, never
 * consumed as a declaration or proof. Parameters are not fields. */
static Atom *describe_field(Typing *c, const FieldPlan *field) {
    if (!spend(c)) return NULL;
    if (!field) return sym(c, "Data");
    if (field->shape == CHILD) return sym(c, "Child");
    if (field->shape == CHILDREN_AT)
        return one(c, "Each", describe_field(c, field->right));
    Atom *left = describe_field(c, field->left);
    return two(c, "Components", left, describe_field(c, field->right));
}

static Atom *describe_family(Typing *c, Family *f) {
    size_t n = (size_t)f->size + 1;
    if (n > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **ctors = arena_alloc(c->arena, n * sizeof *ctors);
    if (!ctors || !(ctors[0] = sym(c, "Constructors"))) return NULL;
    for (unsigned i = 0; i < f->size; ++i) {
        Constructor *k = &f->constructors[i];
        size_t m = (size_t)(k->arity - f->parameters) + 1;
        if (m > SIZE_MAX / sizeof(Atom *)) return NULL;
        Atom **items = arena_alloc(c->arena, m * sizeof *items);
        if (!items || !(items[0] = sym(c, "Fields"))) return NULL;
        for (size_t j = 1; j < m; ++j) {
            items[j] = describe_field(c, k->fields[f->parameters + j - 1]);
            if (!items[j]) return NULL;
        }
        Atom *fields = atom_expr(c->arena, items, m);
        ctors[i+1] = fields ? atom_expr3(c->arena, k->name, k->type, fields) : NULL;
        if (!ctors[i+1]) return NULL;
    }
    return three(c, "Inductive", atom_int(c->arena, f->parameters), f->type, atom_expr(c->arena, ctors, n));
}
