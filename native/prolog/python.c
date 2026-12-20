#include "internal.h"
#include "foreign.h"

/* CeTTa's object provider owns the interpreter and all Python references.
 * These conversions only choose the Prolog presentation of its results. */
static Atom *operation(Pl *p, Name op, Atom **args, unsigned n) {
    CettaCallOutcome outcome;
    if (!p->python) {
        p->python = cetta_foreign_runtime_new();
        if (!p->python)
            pl_exhausted();
        cetta_foreign_enable_objects(p->python, NULL);
    }
    Atom *id = atom_symbol(p->heap, op);
    if (!id)
        pl_exhausted();
    if (!cetta_foreign_call_native(p->python, NULL, p->heap, id, args, n, &outcome)) {
        pl_error(p, "existence_error", "python_environment", atom(p, "python"));
        return NULL;
    }
    if (outcome.kind != CETTA_CALL_VALUE || !outcome.term) {
        pl_error(p, "python_error", "operation", atom(p, op));
        return NULL;
    }
    return outcome.term;
}

static Atom *lookup(Pl *p, Atom *obj, Name name) {
    Atom *key = atom_string(p->heap, name);
    if (!key)
        pl_exhausted();
    return operation(p, "py:get", (Atom *[]){obj, key}, 2);
}

static Atom *argument(Pl *p, Term *value, unsigned depth) {
    if (depth > 512) {
        pl_error(p, "resource_error", "term_depth", NULL);
        return NULL;
    }
    if (pl_tag(value) == VARIABLE) {
        pl_instantiation(p);
        return NULL;
    }
    if (has(value, "@", 1)) {
        Term *arg0 = arg(value, 0);
        if (has(arg0, "none", 0))
            return operation(p, "py:none", NULL, 0);
        if (has(arg0, "false", 0) || has(arg0, "true", 0))
            return atom_bool(p->heap, has(arg0, "true", 0));
    }
    if (pl_is_cell(p, value) || pl_is_nil(p, value)) {
        Term **xs;
        size_t n;
        if (!pl_items(p, value, false, &xs, &n))
            return NULL;
        Atom **items = pl_raw(p->heap, (n + 1) * sizeof(*items));
        for (size_t i = 0; i < n; ++i)
            if (!(items[i] = argument(p, xs[i], depth + 1)))
                return NULL;
        return atom_expr(p->heap, items, n);
    }
    if (pl_compound(value) && !strcmp(pl_name(value), "-")) {
        unsigned n = pl_arity(value);
        Atom **items = pl_raw(p->heap, (n + 1) * sizeof(*items));
        for (unsigned i = 0; i < n; ++i)
            if (!(items[i] = argument(p, arg(value, i), depth + 1)))
                return NULL;
        return operation(p, "py:tuple", items, n);
    }
    if (pl_compound(value) || (pl_tag(value) == PL_OPAQUE && pl_is_reference(pl_leaf_atom(value)))) {
        pl_type(p, "py_term", value);
        return NULL;
    }
    return pl_capture_term(p, value, p->heap);
}

static Atom *invoke(Pl *p, Term *spec) {
    Atom *object = NULL;
    if (has(spec, ":", 2)) {
        Term *base = arg(spec, 0);
        if (pl_tag(base) == PL_OPAQUE && !pl_is_reference(pl_leaf_atom(base)))
            object = pl_leaf_atom(base);
        else {
            Name module = pl_as_text(p, base);
            if (!module)
                return NULL;
            object = operation(p, "py:import", (Atom *[]){atom_string(p->heap, module)}, 1);
        }
        spec = arg(spec, 1);
    } else
        object = operation(p, "py:import", (Atom *[]){atom_string(p->heap, "builtins")}, 1);
    while (object) {
        Term *part = has(spec, ":", 2) ? arg(spec, 0) : spec;
        if (!pl_callable(part)) {
            pl_type(p, "callable", part);
            return NULL;
        }
        object = lookup(p, object, pl_name(part));
        if (!object)
            return NULL;
        unsigned n = pl_arity(part);
        if (pl_compound(part)) {
            Atom **args = pl_raw(p->heap, (n + 1) * sizeof(*args));
            args[0] = object;
            for (unsigned i = 0; i < n; ++i)
                if (!(args[i + 1] = argument(p, arg(part, i), 0)))
                    return NULL;
            object = operation(p, "py:call", args, n + 1);
        }
        if (part == spec)
            break;
        spec = arg(spec, 1);
    }
    return object;
}

typedef struct Sequence {
    struct Sequence *outer;
    void *object;
} Sequence;

static Term *result(Pl *p, Atom *value, bool strings, bool objects, Sequence *outer,
                    unsigned depth) {
    if (depth > 512) {
        pl_error(p, "resource_error", "term_depth", NULL);
        return NULL;
    }
    if (value->kind != ATOM_GROUNDED)
        goto unsupported;
    switch (value->ground.gkind) {
    case GV_INT: return integer(p, value->ground.ival);
    case GV_FLOAT: return real(p, value->ground.fval);
    case GV_STRING:
        if (strings)
            return pl_string(p, value);
        return atom(p, pl_string_spelling(p, pl_string(p, value)));
    case GV_BOOL: return unary(p, "@", atom(p, value->ground.bval ? "true" : "false"));
    case GV_BIGINT: return pl_owned_leaf(p, value);
    case GV_FOREIGN: break;
    default: goto unsupported;
    }
    if (objects)
        return pl_owned_leaf(p, value);
    Atom *type = lookup(p, value, "__class__");
    Atom *name = type ? lookup(p, type, "__name__") : NULL;
    if (!name)
        return NULL;
    if (name->kind != ATOM_GROUNDED || name->ground.gkind != GV_STRING)
        goto unsupported;
    Name kind = name->ground.sval;
    if (!strcmp(kind, "NoneType"))
        return unary(p, "@", atom(p, "none"));
    if (strcmp(kind, "list") && strcmp(kind, "tuple"))
        return pl_owned_leaf(p, value);
    Sequence current = {outer, cetta_foreign_object_borrow(value)};
    for (Sequence *i = outer; i; i = i->outer)
        if (i->object == current.object) {
            pl_error(p, "representation_error", "cyclic_term", NULL);
            return NULL;
        }
    Atom *items = operation(p, "py:to-tuple", &value, 1);
    if (!items)
        return NULL;
    if (items->kind != ATOM_EXPR)
        goto unsupported;
    size_t n = items->expr.len;
    Term **fields = pl_raw(p->heap, (n + 1) * sizeof(*fields));
    for (size_t i = 0; i < n; i++)
        if (!(fields[i] = result(p, items->expr.elems[i], strings, false, &current, depth + 1)))
            return NULL;
    if (!strcmp(kind, "list"))
        return pl_list(p, fields, n);
    if (n > PL_MAX_ARITY) {
        pl_error(p, "representation_error", "max_arity", NULL);
        return NULL;
    }
    Term *tuple = pl_application(p, intern(p, "-"), n);
    pl_fill(tuple, 0, fields, n);
    return tuple;
unsupported:
    pl_error(p, "representation_error", "py_term", NULL);
    return NULL;
}

bool pl_python(Pl *p, Term *t) {
    Term *spec = arg(t, 0);
    if (has(t, "$py_is_object", 1))
        return pl_tag(spec) == PL_OPAQUE && cetta_foreign_object_borrow(pl_leaf_atom(spec));
    if (!pl_acyclic(p, spec))
        return pl_error(p, "representation_error", "cyclic_term", NULL);
    Term **opts;
    size_t n;
    if (!pl_items(p, arg(t, 2), false, &opts, &n))
        return false;
    bool strings = false, objects = false;
    for (size_t i = 0; i < n; ++i) {
        Term *opt = opts[i];
        if (has(opt, "py_string_as", 1) &&
            (has(arg(opt, 0), "string", 0) || has(arg(opt, 0), "atom", 0)))
            strings = has(arg(opt, 0), "string", 0);
        else if (has(opt, "py_object", 1) &&
                 (has(arg(opt, 0), "true", 0) || has(arg(opt, 0), "false", 0)))
            objects = has(arg(opt, 0), "true", 0);
        else
            return pl_domain(p, "python_option", opt);
    }
    Atom *answer = invoke(p, spec);
    if (!answer)
        return false;
    Term *value = result(p, answer, strings, objects, NULL, 0);
    return value && unify(p, arg(t, 1), value);
}
