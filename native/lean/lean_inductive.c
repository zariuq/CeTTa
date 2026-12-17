/* Inductive declaration admission. A constructor field is read once as
 * a telescope. The same telescope determines positivity, the induction
 * hypothesis and the recursive call. Exported recursors are comparisons,
 * never premises of the construction. */
#include "lean_kernel.h"
#include "atom.h"
#include <string.h>

typedef struct {
    LeanTerm var, type;
} Binding;

typedef struct {
    Binding *items;
    uint32_t count;
} Telescope;

typedef struct {
    Telescope inputs;
    LeanTerm target;
    uint32_t family; /* one based, zero for an ordinary field */
} Recursive;

typedef struct {
    LeanTerm name, prefix, result;
    const LeanDecl *decl;
    Telescope fields;
    Recursive *recursive;
    Binding minor;
} Constructor;

typedef struct {
    LeanTerm name, prefix, rec_name;
    const LeanDecl *decl;
    Telescope indices;
    Binding motive, major;
    Constructor *ctors;
    uint32_t count;
    LeanDecl *claim;
} Family;

typedef struct {
    LeanKernel *k;
    Arena storage;
    TcTermMemo occurs;
    LeanBlock *source;
    LeanTerm levels, result_level, rec_levels;
    Telescope params, motives, minors;
    Family *families;
    uint32_t size, fresh;
    bool recursive, reflexive, large, singleton;
} Inductive;

static void *allocate(Inductive *b, size_t count, size_t size) {
    if (!count) return NULL;
    void *p = count <= SIZE_MAX / size && arena_try_reserve(&b->storage, count*size)
        ? arena_alloc(&b->storage, count*size) : NULL;
    if (p) memset(p, 0, count*size);
    else lean_fail(b->k, LEAN_RESOURCE, "telescope");
    return p;
}

static LeanTerm local(Inductive *b) {
    if (b->fresh == UINT32_MAX) { lean_fail(b->k, LEAN_RESOURCE, "local names"); return 0; }
    return local_name(b->k, ++b->fresh);
}

static LeanTerm apply(LeanKernel *k, LeanTerm x, Telescope tel) {
    for (uint32_t i = 0; x && i < tel.count; ++i) x = app(k, x, tel.items[i].var);
    return x;
}

static LeanTerm abstract(LeanKernel *k, LeanTag op, Telescope tel, LeanTerm body) {
    for (uint32_t i = tel.count; body && i; --i) {
        Binding field = tel.items[i-1];
        body = abstract_as(k, op, field.var, field.type, body);
    }
    return body;
}

static LeanTerm reduced(LeanKernel *k, LeanTerm ctx, LeanTerm x) {
    return result(k, lean_whnf(k, ctx, x));
}

static LeanTerm levels(Inductive *b, LeanTerm params) {
    LeanKernel *k = b->k;
    uint32_t n = width(k, params);
    LeanTerm *ls = allocate(b, n, sizeof(LeanTerm));
    if (n && !ls) return 0;
    for (uint32_t i = 0; i < n; ++i) ls[i] = LEAN_NODE(k, L_PARAM, part(k, params, i));
    return lean_vector(k, ls, n);
}

enum { ABSENT = 1, PRESENT, UNIFORM };

static bool occurs(Inductive *b, LeanTerm term) {
    LeanKernel *k = b->k;
    if (!width(k, term)) return false;
    LeanTerm cached = tc_memo_get(&b->occurs, term);
    if (cached) return cached != ABSENT;
    if (!lean_tick(k)) return true;
    bool found = false;
    if (tag(k, term) == L_CONST) {
        for (uint32_t i = 0; i < b->source->families; ++i)
            found |= first(k, term) == b->source->decls[i].name;
    } else if (tag(k, term) == L_PROJ) {
        found = occurs(b, third(k, term));
    } else {
        for (uint32_t i = 1; !found && i < width(k, term); ++i) found = occurs(b, part(k, term, i));
    }
    lean_put(k, &b->occurs, term, found ? PRESENT : ABSENT);
    return found;
}

/* Inspect the original telescope before reduction can discard a field
 * argument. After opening the parameters each family has a fixed prefix,
 * unchanged beneath further binders. Stop at that whole prefix, leaving
 * every index and every enclosing expression subject to the same test. */
static bool uniform(Inductive *b, LeanTerm t) {
    LeanKernel *k = b->k;
    if (!occurs(b, t)) return !k->status;
    if (tc_memo_get(&b->occurs, t) == UNIFORM) return true;
    if (!lean_tick(k)) return false;
    LeanTag op = tag(k, t);
    if (op == L_APP || op == L_CONST) {
        for (uint32_t i = 0; i < b->source->families; ++i)
            if (t == b->families[i].prefix) return lean_put(k, &b->occurs, t, UNIFORM);
        if (op == L_CONST) return false;
    }
    if (op == L_PROJ) {
        if (!uniform(b, third(k, t))) return false;
    } else {
        for (uint32_t i = 1; i < width(k, t); ++i)
            if (!uniform(b, part(k, t, i))) return false;
    }
    return lean_put(k, &b->occurs, t, UNIFORM);
}

static bool reserved(LeanKernel *k, LeanTerm name) {
    while (name && first(k, name) != k->anonymous) name = first(k, name);
    return name && name == lean_name(k, "_nested");
}

static LeanDecl *find_input(Inductive *b, LeanDeclKind kind, LeanTerm name) {
    for (uint32_t i = 0; i < b->source->size; ++i) {
        LeanDecl *d = b->source->decls+i;
        if (d->kind == kind && d->name == name) return d;
    }
    return NULL;
}

/* Open arguments common to a mutual family with the same fresh locals.
 * Check their domains in the context before each corresponding binder. */
static LeanTerm local_domain(LeanKernel *k, LeanTerm type) {
    while (tag(k, type) == L_APP) {
        LeanTerm f = first(k, type);
        bool two = tag(k, f) == L_APP;
        LeanTerm h = two ? first(k, f) : f;
        if (tag(k, h) != L_CONST) break;
        LeanTerm name = first(k, h);
        if (two ? name != lean_name(k, "optParam") && name != lean_name(k, "autoParam")
                : name != lean_name(k, "outParam") && name != lean_name(k, "semiOutParam")) break;
        LeanTerm plain = second(k, two ? f : type);
        if (!lean_compare(k, k->nil, type, plain)) break;
        type = plain;
    }
    return type;
}

static bool open_params(Inductive *b, LeanTerm *type, bool initial) {
    LeanKernel *k = b->k;
    LeanTerm raw = *type, ctx = k->nil;
    for (uint32_t i = 0; i < b->params.count; ++i) {
        raw = reduced(k, ctx, raw);
        *type = reduced(k, k->nil, *type);
        if (tag(k, raw) != L_PI || tag(k, *type) != L_PI) return false;
        Binding *p = &b->params.items[i];
        if (initial) *p = (Binding){local(b), local_domain(k, domain(k, *type))};
        else {
            LeanTerm expected = p->type;
            for (uint32_t j = i; j; --j) {
                LeanTerm binder = b->params.items[j-1].var;
                expected = tc_binder_capture(k->terms, &binder, 1, expected);
                if (!expected) return false;
            }
            for (uint32_t j = 0; j < i; ++j) expected = first(k, expected);
            if (!lean_compare(k, ctx, domain(k, raw), expected)) return false;
        }
        ctx = extend(k, ctx, domain(k, raw));
        raw = body_of(k, raw);
        *type = lean_open(k, *type, p->var);
    }
    return true;
}

static bool read_family(Inductive *b, Family *f, LeanTerm type, uint32_t claimed) {
    LeanKernel *k = b->k;
    LeanTerm t = reduced(k, k->nil, type);
    size_t count = 0, capacity = 0;
    Binding *arguments = NULL;
    while (tag(k, t) == L_PI) {
        if (!lean_reserve(k, (void **)&arguments, &capacity, count+1, sizeof(*arguments))) {
            free(arguments);
            return false;
        }
        LeanTerm x = local(b);
        arguments[count++] = (Binding){x, local_domain(k, domain(k, t))};
        t = reduced(k, k->nil, lean_open(k, t, x));
    }
    if (tag(k, t) != L_SORT || count != claimed) { free(arguments); return false; }
    f->indices.count = (uint32_t)count;
    f->indices.items = allocate(b, count, sizeof(*arguments));
    if (count && !f->indices.items) { free(arguments); return false; }
    if (count) memcpy(f->indices.items, arguments, count*sizeof(*arguments));
    free(arguments);
    f->major = (Binding){local(b), apply(k, f->prefix, f->indices)};
    if (!b->result_level) b->result_level = first(k, t);
    return lean_level_eq(k, b->result_level, first(k, t));
}

static LeanTerm specialize(LeanKernel *k, const LeanDecl *declaration, LeanTerm prefix) {
    uint32_t count;
    LeanTerm h = lean_spine(k, prefix, &count);
    LeanTerm t = lean_container_type(k, declaration, second(k, h));
    for (uint32_t i = count; i; --i) {
        if (tag(k, t) != L_PI) return 0;
        t = lean_open(k, t, lean_arg(k, prefix, i-1));
    }
    return t;
}

/* An installed container specialized at its parameters contributes
 * another motive. Its parameters may mention only the block parameters,
 * never a constructor field or a higher-order index. */
static bool add_nested(Inductive *b, const LeanDecl *d, LeanTerm prefix) {
    LeanKernel *k = b->k;
    if (b->size == b->source->recursors || d->kind != LD_FAMILY || width(k, d->members) != 1)
        return false;
    /* With indices still to come the prefix denotes a family, e.g.
     * Forall₂ (R a) : List A → List B → Prop. Abstract only the block
     * parameters, then check against the container's remaining telescope.
     * A captured constructor field must still fail the closure test. */
    LeanTerm closed = abstract(k, L_LAM, b->params, prefix);
    if (!closed || tc_locally_closed(k->terms, closed) != TC_DECIDED_ADMITTED) return false;
    LeanTerm family = specialize(k, d, prefix);
    LeanTerm type = abstract(k, L_PI, b->params, family);
    if (!family || !lean_formation(k, type, NULL, NULL) ||
        !lean_check(k, k->nil, closed, type)) return false;
    Family *f = &b->families[b->size++];
    f->name = d->name;
    f->prefix = prefix;
    char suffix[32];
    snprintf(suffix, sizeof suffix, "rec_%u", b->size - b->source->families);
    f->rec_name = lean_suffix(k, b->families[0].name, suffix);
    if (!read_family(b, f, family, d->indices)) return false;
    f->count = width(k, d->ctors);
    f->ctors = allocate(b, f->count, sizeof(Constructor));
    if (f->count && !f->ctors) return false;
    for (uint32_t j = 0; j < f->count; ++j) f->ctors[j].name = part(k, d->ctors, j);
    return true;
}

static uint32_t target(Inductive *b, LeanTerm t, bool nest) {
    LeanKernel *k = b->k;
    uint32_t n;
    LeanTerm h = lean_spine(k, t, &n);
    if (tag(k, h) != L_CONST) return 0;
    const LeanDecl *d = lean_find(k, first(k, h));
    if (!d || d->kind != LD_FAMILY || n < d->num_params || n-d->num_params != d->indices)
        return 0;
    for (uint32_t i = 0; i < d->indices; ++i) {
        if (occurs(b, second(k, t))) return 0;
        t = first(k, t);
    }
    for (uint32_t i = 0; i < b->size; ++i) {
        if (b->families[i].prefix == t) return i+1;
        if (i < b->source->families && b->families[i].name == d->name) return 0;
    }
    return nest && occurs(b, t) && add_nested(b, d, t) ? b->size : 0;
}

static bool read_recursive(Inductive *b, LeanTerm type, Recursive *out) {
    LeanKernel *k = b->k;
    /* A field that cannot mention this block needs no positivity work. */
    if (!occurs(b, type)) return true;
    LeanTerm t = reduced(k, k->nil, type);
    size_t count = 0, cap = 0;
    Binding *args = NULL;
    while (tag(k, t) == L_PI) {
        if (occurs(b, domain(k, t)) ||
            !lean_reserve(k, (void **)&args, &cap, count+1, sizeof(Binding))) {
            free(args);
            return false;
        }
        LeanTerm x = local(b);
        args[count++] = (Binding){x, local_domain(k, domain(k, t))};
        t = reduced(k, k->nil, lean_open(k, t, x));
    }
    if (count) {
        out->inputs.items = allocate(b, count, sizeof(Binding));
        if (!out->inputs.items) { free(args); return false; }
        memcpy(out->inputs.items, args, count*sizeof(Binding));
    }
    out->inputs.count = (uint32_t)count;
    free(args);
    if (!t) return false;
    if (!occurs(b, t)) return true;
    out->family = target(b, t, true);
    out->target = t;
    return out->family != 0;
}

/* A structure's eta equation contains the syntactic field universe.
 * The inferred sorting judgment may have simplified imax. Read the
 * original product universes from its checked premises. */
static LeanTerm field_universe(LeanKernel *k, LeanProof p) {
    const LeanStep *ty = lean_step(k, p);
    if (!ty || !lean_tick(k)) return 0;
    if (ty->why == LT_WEAKEN || ty->why == LT_CONTEXT) return field_universe(k, ty->premise[0]);
    if (ty->why == LT_PI)
        return LEAN_NODE(k, L_IMAX, field_universe(k, ty->premise[0]), field_universe(k, ty->premise[1]));
    return first(k, ty->b);
}

static bool read_constructor(Inductive *b, uint32_t family, Constructor *c) {
    LeanKernel *k = b->k;
    Family *f = &b->families[family];
    bool generated = family >= b->source->families;
    LeanDecl *source = generated ? NULL : find_input(b, LD_CTOR, c->name);
    c->decl = source;
    const LeanDecl *d = generated ? lean_find(k, c->name) : source;
    if (!d || d->kind != LD_CTOR || d->family != f->name) return false;
    LeanTerm raw = d->type, type = raw, ctx = k->nil;
    if (!generated) {
        if (d->params != k->parameters || d->num_params != b->params.count ||
            d->ordinal != (uint32_t)(c-f->ctors) || !lean_formation(k, type, NULL, NULL) ||
            !open_params(b, &type, false)) return lean_fail(k, LEAN_REFUSE, "constructor parameters");
        for (uint32_t i = 0; i < b->params.count; ++i) {
            if (tag(k, raw) != L_PI || occurs(b, domain(k, raw)))
                return lean_fail(k, LEAN_REFUSE, "constructor parameter domain");
            ctx = extend(k, ctx, domain(k, raw));
            raw = body_of(k, raw);
        }
        if (!uniform(b, type))
            return lean_fail(k, LEAN_REFUSE, "nonuniform inductive occurrence");
        c->prefix = apply(k, constant(k, d->name, b->levels), b->params);
    } else {
        uint32_t argc;
        LeanTerm h = lean_spine(k, f->prefix, &argc);
        type = specialize(k, d, f->prefix);
        c->prefix = constant(k, d->name, second(k, h));
        for (uint32_t i = argc; i; --i) c->prefix = app(k, c->prefix, lean_arg(k, f->prefix, i-1));
    }
    /* Count binders from the type, before allocating from any input count. */
    uint32_t n = 0;
    for (LeanTerm it = type; tag(k, it) == L_PI; it = body_of(k, it)) ++n;
    if (n != d->fields) return lean_fail(k, LEAN_REFUSE, "constructor field count");
    c->fields = (Telescope){allocate(b, n, sizeof(Binding)), n};
    c->recursive = allocate(b, n, sizeof(*c->recursive));
    LeanTerm *field_levels = source && n ? allocate(b, n, sizeof(LeanTerm)) : NULL;
    if (source && n && !field_levels) return false;
    if (n && (!c->fields.items || !c->recursive)) return false;
    bool check_large = b->source->families == 1 && b->source->constructors == 1 &&
                       !lean_level_positive(k, b->result_level);
    for (uint32_t i = 0; i < n; ++i) {
        LeanTerm domain_type = local_domain(k, domain(k, type)), x = local(b);
        c->fields.items[i] = (Binding){x, domain_type};
        if (occurs(b, domain_type)) {
            b->recursive = true;
            b->reflexive |= tag(k, domain_type) == L_PI;
        }
        if (!read_recursive(b, domain_type, c->recursive+i))
            return lean_fail(k, LEAN_REFUSE, "strict positivity");
        if (!generated) {
            LeanProof ty = lean_expose(k, lean_infer(k, ctx, domain(k, raw)), L_SORT);
            if (!ty) return false;
            LeanTerm level = first(k, result(k, ty));
            field_levels[i] = field_universe(k, ty);
            if (!lean_level_eq(k, b->result_level, k->zero) && !lean_level_le(k, level, b->result_level))
                return lean_fail(k, LEAN_REFUSE, "constructor universe");
            if (check_large && !lean_level_eq(k, level, k->zero)) {
                LeanTerm end = body_of(k, type);
                uint32_t depth = 0;
                while (tag(k, end) == L_PI) { end = body_of(k, end); ++depth; }
                bool forced = false;
                for (; tag(k, end) == L_APP; end = first(k, end))
                    forced |= second(k, end) == var(k, depth);
                if (!forced) b->large = false;
            }
            ctx = extend(k, ctx, domain(k, raw));
            raw = body_of(k, raw);
        }
        type = lean_open(k, type, x);
    }
    c->result = type;
    if (source) source->field_levels = lean_vector(k, field_levels, n);
    if (target(b, type, false) != family + 1)
        return lean_fail(k, LEAN_REFUSE, "constructor result");
    return true;
}

static LeanTerm indices(LeanKernel *k, LeanTerm fn, LeanTerm target_type, uint32_t count) {
    for (uint32_t i = count; i; --i) fn = app(k, fn, lean_arg(k, target_type, i-1));
    return fn;
}

/* The hypothesis and recursive call differ only in the binder used on
 * the field telescope and in the function applied to its conclusion. */
static LeanTerm hypothesis(Inductive *b, LeanTag op, const Recursive *r, LeanTerm field) {
    LeanKernel *k = b->k;
    Family *f = b->families + r->family - 1;
    LeanTerm fn = f->motive.var;
    if (op == L_LAM) {
        fn = constant(k, f->rec_name, b->rec_levels);
        fn = apply(k, apply(k, apply(k, fn, b->params), b->motives), b->minors);
    }
    fn = indices(k, fn, r->target, f->indices.count);
    LeanTerm value = app(k, fn, apply(k, field, r->inputs));
    return abstract(k, op, r->inputs, value);
}

static LeanTerm minor_type(Inductive *b, Family *f, Constructor *c) {
    LeanKernel *k = b->k;
    LeanTerm motive = indices(k, f->motive.var, c->result, f->indices.count);
    LeanTerm type = app(k, motive, apply(k, c->prefix, c->fields));
    for (uint32_t i = c->fields.count; i; --i) {
        Recursive *r = c->recursive+i-1;
        if (r->family) type = arrow(k, hypothesis(b, L_PI, r, c->fields.items[i-1].var), type);
    }
    return abstract(k, L_PI, c->fields, type);
}

static LeanTerm close_equation(Inductive *b, Constructor *c, LeanTag op, LeanTerm body) {
    LeanKernel *k = b->k;
    body = abstract(k, op, c->fields, body);
    body = abstract(k, op, b->minors, body);
    body = abstract(k, op, b->motives, body);
    return abstract(k, op, b->params, body);
}

static LeanTerm equation(Inductive *b, Constructor *c) {
    LeanKernel *k = b->k;
    LeanTerm body = apply(k, c->minor.var, c->fields);
    for (uint32_t i = 0; i < c->fields.count; ++i) {
        Recursive *r = c->recursive+i;
        if (r->family) body = app(k, body, hypothesis(b, L_LAM, r, c->fields.items[i].var));
    }
    return close_equation(b, c, L_LAM, body);
}

/* Preserve the actual constructor instance. A nested recursor can
 * range over List (Tree α), for example, while its sole parameter is α.
 * The motive belongs to this family regardless of export order. */
static bool record_equation(Inductive *b, Family *f, Constructor *c, LeanEquation *eq) {
    LeanKernel *k = b->k;
    LeanTerm rec = constant(k, f->rec_name, b->rec_levels);
    rec = apply(k, apply(k, apply(k, rec, b->params), b->motives), b->minors);
    LeanTerm obj = apply(k, c->prefix, c->fields);
    LeanTerm lhs = app(k, indices(k, rec, c->result, f->indices.count), obj);
    LeanTerm ty = app(k, indices(k, f->motive.var, c->result, f->indices.count), obj);
    eq->lhs = close_equation(b, c, L_LAM, lhs);
    eq->type = close_equation(b, c, L_PI, ty);
    return eq->lhs && eq->type && !k->status;
}

static bool recursors(Inductive *b) {
    LeanKernel *k = b->k;
    if (b->size != b->source->recursors) return lean_fail(k, LEAN_REFUSE, "recursor count");
    for (uint32_t i = 0; i < b->source->families; ++i) {
        LeanDecl *d = &b->source->decls[i];
        if (d->nested != b->size-b->source->families || d->recursive != b->recursive ||
            d->reflexive != b->reflexive) return lean_fail(k, LEAN_REFUSE, "inductive flags");
    }
    uint32_t total = 0;
    for (uint32_t i = 0; i < b->size; ++i) {
        Family *f = b->families+i;
        f->claim = find_input(b, LD_REC, f->rec_name);
        if (!f->claim || total > UINT32_MAX - f->count) return lean_fail(k, LEAN_REFUSE, "recursor name");
        total += f->count;
    }
    b->singleton = b->size == 1 && lean_level_eq(k, b->result_level, k->zero) &&
        b->families[0].count == 1 && !b->families[0].ctors[0].fields.count;
    LeanTerm params = b->families[0].claim->params;
    if (width(k, params) != width(k, k->parameters) + b->large) return false;
    for (uint32_t j = 0; j < width(k, k->parameters); ++j)
        if (part(k, k->parameters, j) != part(k, params, j + b->large)) return false;
    LeanTerm elim = b->large ? LEAN_NODE(k, L_PARAM, part(k, params, 0)) : k->zero;
    b->rec_levels = levels(b, params);
    b->motives = (Telescope){allocate(b, b->size, sizeof(Binding)), b->size};
    b->minors = (Telescope){allocate(b, total, sizeof(Binding)), total};
    if (k->status) return false;
    uint32_t minor = 0;
    for (uint32_t i = 0; i < b->size; ++i) {
        Family *f = b->families+i;
        LeanTerm domain = arrow(k, f->major.type, sort(k, elim));
        f->motive = (Binding){local(b), abstract(k, L_PI, f->indices, domain)};
        b->motives.items[i] = f->motive;
    }
    for (uint32_t i = 0; i < b->size; ++i) {
        Family *f = b->families+i;
        for (uint32_t j = 0; j < f->count; ++j) {
            Constructor *c = f->ctors+j;
            c->minor = (Binding){local(b), minor_type(b, f, c)};
            b->minors.items[minor++] = c->minor;
        }
    }
    for (uint32_t i = 0; i < b->size; ++i) {
        Family *f = b->families+i;
        LeanDecl *r = f->claim;
        if (r->params != params || r->members != b->source->decls[0].members ||
            r->num_params != b->params.count || r->indices != f->indices.count ||
            r->motives != b->size || r->minors != total || r->singleton != b->singleton ||
            r->rule_count != f->count) return lean_fail(k, LEAN_REFUSE, "recursor metadata");
        LeanTerm body = app(k, apply(k, f->motive.var, f->indices), f->major.var);
        LeanTerm type = forall(k, f->major.var, f->major.type, body);
        type = abstract(k, L_PI, f->indices, type);
        type = abstract(k, L_PI, b->minors, type);
        type = abstract(k, L_PI, b->motives, type);
        type = abstract(k, L_PI, b->params, type);
        if (!type || type != r->type) return lean_fail(k, LEAN_REFUSE, "recursor type");
        for (uint32_t j = 0; j < f->count; ++j) {
            Constructor *ctor = f->ctors+j;
            LeanEquation *eq = r->rules+j;
            if (eq->constructor != ctor->name || eq->fields != ctor->fields.count ||
                eq->value != equation(b, ctor)) return lean_fail(k, LEAN_REFUSE, "recursor equation");
            if (k->retain_equations && !record_equation(b, f, ctor, eq)) return false;
        }
        r->family = f->name;
    }
    return !k->status;
}

static bool construct(Inductive *b) {
    LeanKernel *k = b->k;
    LeanBlock *source = b->source;
    LeanDecl *d = source->decls;
    if (source->families > source->recursors || width(k, d->members) != source->families)
        return lean_fail(k, LEAN_REFUSE, "mutual block");
    for (uint32_t i = 0; i < source->size; ++i) {
        LeanTerm name = source->decls[i].name;
        if (lean_find(k, name) || reserved(k, name)) return lean_fail(k, LEAN_REFUSE, "inductive name");
        for (uint32_t j = 0; j < i; ++j)
            if (source->decls[j].name == name) return lean_fail(k, LEAN_REFUSE, "duplicate block name");
    }
    b->levels = levels(b, d->params);
    b->families = allocate(b, source->recursors, sizeof(Family));
    if (k->status) return false;
    /* This upper bound comes from the actual telescope, before allocation. */
    uint32_t parameters = 0;
    for (LeanTerm it = d->type; tag(k, it) == L_PI; it = body_of(k, it)) ++parameters;
    if (parameters < d->num_params) return lean_fail(k, LEAN_REFUSE, "parameter count");
    b->params = (Telescope){allocate(b, d->num_params, sizeof(Binding)), d->num_params};
    if (k->status) return false;
    uint32_t total = 0;
    for (uint32_t i = 0; i < source->families; ++i) {
        LeanTerm name = part(k, d->members, i);
        LeanDecl *decl = find_input(b, LD_FAMILY, name);
        if (!decl || decl->members != d->members || decl->params != d->params ||
            decl->num_params != d->num_params || !lean_formation(k, decl->type, NULL, NULL))
            return lean_fail(k, LEAN_REFUSE, "inductive type");
        LeanTerm type = decl->type;
        if (!open_params(b, &type, i == 0)) return lean_fail(k, LEAN_REFUSE, "inductive parameters");
        Family *f = &b->families[i];
        f->decl = decl;
        f->name = name;
        f->prefix = apply(k, constant(k, name, b->levels), b->params);
        f->rec_name = lean_suffix(k, name, "rec");
        if (!read_family(b, f, type, decl->indices)) return lean_fail(k, LEAN_REFUSE, "family telescope");
        f->count = width(k, decl->ctors);
        if (f->count > source->constructors-total) return false;
        total += f->count;
        f->ctors = allocate(b, f->count, sizeof(Constructor));
        if (k->status) return false;
        for (uint32_t j = 0; j < f->count; ++j) f->ctors[j].name = part(k, decl->ctors, j);
    }
    if (total != source->constructors) return lean_fail(k, LEAN_REFUSE, "constructor count");
    b->size = source->families;
    b->large = lean_level_positive(k, b->result_level) || (b->size == 1 && total <= 1);
    /* A block is simultaneous. Use its declared family order, followed
     * by each family's constructors and finally the full recursor list.
     * The export can permute all three arrays independently. */
    for (uint32_t i = 0; i < source->families; ++i)
        if (!lean_install(k, b->families[i].decl)) return false;
    /* The worklist grows when a field specializes an installed container. */
    for (uint32_t i = 0; i < b->size; ++i)
        for (uint32_t j = 0; j < b->families[i].count; ++j)
            if (!read_constructor(b, i, &b->families[i].ctors[j])) return false;
    if (!recursors(b)) return false;
    for (uint32_t i = 0; i < source->families; ++i) {
        Family *f = b->families+i;
        for (uint32_t j = 0; j < f->count; ++j)
            if (!lean_install(k, f->ctors[j].decl)) return false;
    }
    for (uint32_t i = 0; i < b->size; ++i)
        if (!lean_install(k, b->families[i].claim)) return false;
    return true;
}

bool lean_inductive(LeanKernel *k, LeanBlock *block) {
    Inductive b = {.k=k, .source=block};
    arena_init(&b.storage);
    bool ok = construct(&b);
    free(b.occurs.slots);
    arena_free(&b.storage);
    return ok || lean_fail(k, LEAN_REFUSE, "inductive declaration");
}
