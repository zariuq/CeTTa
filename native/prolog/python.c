#include "activation.h"
#include "foreign.h"
#include <unistd.h>

/* CeTTa's object provider owns the interpreter and all Python references. These
 * conversions only choose the Prolog presentation of its results. What a call makes
 * on its way to the answer lies in the scratch space and goes with it. */

/* The word for the form that an object has in Prolog, and its parts. */
static const char forms[] =
    "from collections.abc import Iterator, Mapping\n"
    "from enum import Enum\n"
    "from fractions import Fraction\n"
    "def key(x):\n"
    "    return str.__str__(x) if isinstance(x, str) else int.__int__(x)\n"
    "def small(x):\n"
    "    return isinstance(x, str) or isinstance(x, int) and -1 << 55 <= x < 1 << 55\n"
    "def form(x, objects, braces):\n"
    "    if x is None: return 'none',\n"
    "    if type(x) is tuple: return 'tuple', *x\n"
    "    if objects: return 'object',\n"
    "    if isinstance(x, str): return 'plain', str.__str__(x)\n"
    "    if isinstance(x, int): return 'plain', int.__int__(x)\n"
    "    if isinstance(x, float): return 'plain', float.__float__(x)\n"
    "    if isinstance(x, tuple): return 'tuple', *x\n"
    "    if isinstance(x, Fraction): return 'fraction', x.numerator, x.denominator\n"
    "    if isinstance(x, Enum): return 'plain', x.name\n"
    "    if isinstance(x, set): return 'set', *x\n"
    "    if isinstance(x, dict):\n"
    "        if braces or not all(map(small, x)):\n"
    "            return 'braces', *(part for pair in x.items() for part in pair)\n"
    "        return 'dict', *(part for k, v in x.items() for part in (key(k), v))\n"
    "    if isinstance(x, Iterator) or (hasattr(type(x), '__getitem__') and\n"
    "                                   not isinstance(x, Mapping)): return 'list', *x\n"
    "    return 'object',\n";

/* The result of an operation, or NULL and what it has raised, if that is no error
 * of this session. */
static Atom *attempt(Pl *p, Name op, Atom **args, size_t n, Atom **raised) {
    CettaCallOutcome outcome;
    *raised = NULL;
    if (!p->python) {
        p->python = cetta_foreign_runtime_new();
        if (!p->python)
            pl_exhausted();
        cetta_foreign_enable_objects(p->python, NULL);
    }
    Atom *id = atom_symbol(&p->scratch, op);
    if (!id || n > UINT32_MAX)
        pl_exhausted();
    if (!cetta_foreign_call_native(p->python, NULL, &p->scratch, id, args, (uint32_t)n,
                                   &outcome)) {
        pl_error(p, "existence_error", "python_environment", atom(p, "python"));
        return NULL;
    }
    if (outcome.kind == CETTA_CALL_VALUE && outcome.term)
        return outcome.term;
    *raised = outcome.term ? outcome.term : id;
    return NULL;
}
/* An exception is (Error (python_error Class Object) _). */
static Atom *python_failure(Pl *p, Name op, Atom *raised) {
    const Atom *error = pl_has(raised, "Error", 2) ? raised->expr.elems[1] : raised;
    if (pl_has(error, "python_error", 2) && error->expr.elems[1]->kind == ATOM_SYMBOL)
        pl_fault(p, binary(p, "python_error",
                           atom(p, pl_symbol_spelling(p, atom_symbol_current_id(error->expr.elems[1]))),
                           pl_fault_culprit(p, error->expr.elems[2])));
    else
        pl_error(p, "python_error", "operation", atom(p, op));
    return NULL;
}
static Atom *operation(Pl *p, Name op, Atom **args, size_t n) {
    Atom *raised, *result = attempt(p, op, args, n, &raised);
    return raised ? python_failure(p, op, raised) : result;
}
static Atom *text(Pl *p, CettaText from) {
    Atom *string = atom_string_n(&p->scratch, from.bytes, from.len);
    if (!string)
        pl_exhausted();
    return string;
}
static Atom *named(Pl *p, Name name) {
    return text(p, (CettaText){.bytes = name, .len = strlen(name)});
}
static Atom *module(Pl *p, Name name) {
    return operation(p, "py:import", (Atom *[]){named(p, name)}, 1);
}
static Atom *builtin(Pl *p, Name name) {
    Atom *raised, *from = module(p, "builtins");
    Atom *value = from ? attempt(p, "py:get", (Atom *[]){from, named(p, name)}, 2, &raised) : NULL;
    if (from && !value && raised)
        pl_atom_existence(p, "python_builtin", pl_symbol_atom(p, name));
    return value;
}
static bool too_deep(Pl *p, unsigned depth) {
    return depth > 512 && (pl_error(p, "resource_error", "term_depth", NULL), true);
}

static Atom *invoke(Pl *, Atom *);
static Atom *argument(Pl *, Atom *, unsigned depth);

static Atom *pair(Pl *p, Atom *key, Atom *value, unsigned depth) {
    Atom *k = argument(p, key, depth), *v = k ? argument(p, value, depth) : NULL;
    Atom *both = v ? atom_expr2(&p->scratch, k, v) : NULL;
    if (v && !both)
        pl_exhausted();
    return both;
}
/* The text that X is, or how it is written. */
static Atom *written(Pl *p, Atom *x) {
    CettaText words;
    if (pl_argument_text(p, x, PL_TEXT_NUMBER | PL_TEXT_LIST, NULL, &words))
        return text(p, words);
    PlText out = {0};
    Atom *result = NULL;
    if (!p->error && pl_write(p, &out, NULL, pl_fault_culprit(p, x), &pl_canonical_style))
        result = text(p, (CettaText){.bytes = out.bytes ? out.bytes : "", .len = out.len});
    pl_drop(out.bytes);
    return result;
}
/* The value of a term that stands for something in Python. */
static Atom *compound(Pl *p, Atom *x, Atom *v, Name name, unsigned n, unsigned depth) {
    Atom **items = pl_raw(&p->scratch, (n + 1) * sizeof(*items)), *part = n ? pl_part(p, v, 0) : NULL;
    CettaText words;
    if (!strcmp(name, "-")) {
        for (unsigned i = 0; i < n; ++i)
            if (!(items[i] = argument(p, pl_part(p, v, i), depth)))
                return NULL;
        return operation(p, "py:tuple", items, n);
    }
    if (n % 2 && !strcmp(name, PL_DICT)) {
        for (unsigned i = 1; i < n; i += 2)
            if (!(items[i / 2] = pair(p, pl_part(p, v, i + 1), pl_part(p, v, i), depth)))
                return NULL;
        return operation(p, "py:dict", items, n / 2);
    }
    if (n != 1)
        goto unknown;
    if (!strcmp(name, "@")) {
        if (pl_has(part, "none", 0))
            return operation(p, "py:none", NULL, 0);
        if (pl_has(part, "true", 0) || pl_has(part, "false", 0))
            return atom_bool(&p->scratch, pl_has(part, "true", 0));
        pl_atom_domain(p, "py_constant", x);
        return NULL;
    }
    if (!strcmp(name, "#"))
        return written(p, part);
    if (!strcmp(name, "string"))
        return pl_argument_text(p, part, PL_TEXT_LIST, "string", &words) ? text(p, words) : NULL;
    if (!strcmp(name, "eval"))
        return invoke(p, part);
    if (!strcmp(name, "py_set")) {
        PlListWalk walk = pl_walk_list(part);
        if (pl_list_end(p, &walk) != PL_LIST_END) {
            pl_atom_type(p, "py_set", x);
            return NULL;
        }
        items[0] = argument(p, part, depth);
        Atom *set = items[0] ? builtin(p, "set") : NULL;
        return set ? operation(p, "py:call", (Atom *[]){set, items[0]}, 2) : NULL;
    }
    if (!strcmp(name, "{}")) {
        size_t count = 1;
        for (const Atom *rest = part; pl_has(rest, ",", 2); rest = pl_part(p, rest, 1))
            ++count;
        items = pl_raw(&p->scratch, count * sizeof(*items));
        for (size_t i = 0; i < count; ++i) {
            bool more = i + 1 < count;
            Atom *one = more ? pl_part(p, part, 0) : part;
            if (!pl_has(one, ":", 2)) {
                pl_atom_type(p, "py_key_value", one);
                return NULL;
            }
            if (!(items[i] = pair(p, pl_part(p, one, 0), pl_part(p, one, 1), depth)))
                return NULL;
            part = more ? pl_part(p, part, 1) : part;
        }
        return operation(p, "py:dict", items, count);
    }
unknown:
    pl_atom_domain(p, "py_term", x);
    return NULL;
}
static Atom *argument(Pl *p, Atom *x, unsigned depth) {
    if (too_deep(p, depth))
        return NULL;
    Atom *v = pl_value(p, x), *item;
    if (v->kind == ATOM_VAR) {
        pl_atom_type(p, "py_term", x);
        return NULL;
    }
    PlListWalk walk = pl_walk_list(v);
    if (pl_list_end(p, &walk) == PL_LIST_END) {
        Atom **items = pl_raw(&p->scratch, (walk.count + 1) * sizeof(*items));
        size_t n = 0;
        for (walk = pl_walk_list(v); pl_next_item(p, &walk, &item) == PL_ITEM; ++n)
            if (!(items[n] = argument(p, item, depth + 1)))
                return NULL;
        return atom_expr(&p->scratch, items, n);
    }
    unsigned n = 0;
    Name name = walk.count ? NULL : pl_called(p, v, &n);
    CettaText words;
    if (v->kind == ATOM_EXPR && name)
        return compound(p, x, v, name, n, depth + 1);
    if (v->kind == ATOM_SYMBOL)
        return pl_argument_text(p, v, 0, "py_term", &words) ? text(p, words) : NULL;
    if (v->kind == ATOM_GROUNDED && !pl_is_opaque(v))
        return v;
    pl_atom_domain(p, "py_term", x);
    return NULL;
}
typedef struct {
    bool strings; /* a str is a string, not an atom */
    bool objects; /* what has no form of its own in CeTTa stays an object */
    bool braces;  /* a dict is {Key:Value, ...} */
} Presentation;

/* The operation can wait in the provider. Its argument image belongs
 * solely to this request. The caller retains its continuation and the
 * rest of the attribute chain in its ordinary movable goal storage. */
typedef struct {
    PlHostRequest host;
    CettaForeignRuntime *provider;
    Arena store;
    Atom *operation, **args;
    uint32_t count;
    Presentation how;
    CettaCallOutcome outcome;
    bool owns, accepted;
} Request;
typedef struct {
    Goal *origin, *wait;
    Atom *to;
    Presentation how;
} Return;

static void perform(PlHostRequest *host) {
    Request *r = (Request *)host;
    r->accepted = cetta_foreign_call_native(r->provider, NULL, &r->store, r->operation,
                                            r->args, r->count, &r->outcome);
}
static void release(void *item) {
    Request *r = item;
    if (!pl_opaque_let_go(item))
        return;
    if (r->host.ready >= 0)
        close(r->host.ready);
    if (r->host.signal >= 0)
        close(r->host.signal);
    if (r->owns)
        arena_free(&r->store);
    free(r);
}
static size_t display(const void *item, char *out, size_t cap) {
    return (size_t)snprintf(out, cap, "<call>(%" PRIu64 ")", ((const Request *)item)->host.is.id);
}
static Atom *inspect(const void *item, Arena *a) {
    (void)item;
    return atom_symbol(a, "PendingCall");
}
static size_t size(const void *item) {
    return ((const Request *)item)->host.charge;
}
static const CettaStructuralClass request_type = {
    "PendingCall", pl_opaque_retain, release, pl_opaque_equal,
    pl_opaque_order, pl_opaque_hash, display, inspect, size
};

static void submit(Pl *p, Return *k, Atom **args, size_t count, Atom *rest) {
    Arena *a = &p->run.scan->terms;
    if (p->last_request == UINT64_MAX || count > UINT32_MAX)
        pl_exhausted();
    Atom *ticket = pl_opaque_atom(p, a, &request_type, sizeof(Request), ++p->last_request);
    Request *r = ticket->ground.ptr;
    r->host.ready = r->host.signal = -1;
    r->host.run = perform;
    r->provider = p->python;
    r->count = (uint32_t)count;
    r->how = k->how;
    if (!arena_try_init_detached(&r->store))
        pl_exhausted();
    r->owns = true;
    r->operation = pl_require_atom(atom_symbol(&r->store, "py:call"));
    r->args = pl_raw(&r->store, count * sizeof(*args));
    for (size_t i = 0; i < count; ++i)
        r->args[i] = pl_require_atom(atom_deep_copy(&r->store, args[i]));
    r->host.charge = sizeof(*r) + arena_accounted_live_bytes(&r->store);
    Goal *g = k->origin;
    Goal *wait = pl_goal(p, WAIT_PROVIDER, g->next, g->handler, g->cut);
    wait->work.result = k->to;
    wait->work.remaining = rest ? pl_require_atom(atom_expr2(a, ticket, rest)) : ticket;
    if (pl_host_submit(p, &r->host))
        k->wait = wait;
}

/* FUNCTION is called with the arguments of PART. Those written Name = Value come
 * last. */
static Atom *called(Pl *p, Atom *function, const Atom *part, unsigned n, Return *k, Atom *rest) {
    Atom **args = pl_raw(&p->scratch, (n + 2) * sizeof(*args));
    Atom **keywords = pl_raw(&p->scratch, (n + 1) * sizeof(*keywords));
    size_t count = 0, more = 0;
    args[count++] = function;
    for (unsigned i = 0; i < n; ++i) {
        Atom *x = pl_part(p, part, i), *value;
        if (pl_has(x, "=", 2))
            value = keywords[more++] = pair(p, pl_part(p, x, 0), pl_part(p, x, 1), 0);
        else if (more)
            value = pl_atom_domain(p, "py_keyword_arg", x) ? x : NULL;
        else
            value = args[count++] = argument(p, x, 0);
        if (!value)
            return NULL;
    }
    if (more && !(args[count++] = operation(p, "py:kwargs", keywords, more)))
        return NULL;
    if (k && p->python && pl_host_slot(p)) {
        submit(p, k, args, count, rest);
        return NULL;
    }
    return operation(p, "py:call", args, count);
}
/* Module:Part:... or Object:Part:... Each part is an attribute, and is called if it
 * has arguments. A call without a module is one of the builtins. */
static Atom *chain(Pl *p, Atom *spec, Atom *value, Return *k) {
    Atom *rest = pl_value(p, spec);
    for (bool more = true; more;) {
        more = pl_has(rest, ":", 2);
        Atom *part = more ? pl_part(p, rest, 0) : rest;
        unsigned n = 0;
        Name name = pl_called(p, part, &n);
        if (!value && cetta_foreign_object_borrow(part))
            value = part;
        else if (!name) {
            pl_atom_type(p, "py_callable", part);
            return NULL;
        } else if (value)
            value = operation(p, "py:get", (Atom *[]){value, named(p, name)}, 2);
        else
            value = part->kind == ATOM_EXPR ? builtin(p, name) : module(p, name);
        if (value && part->kind == ATOM_EXPR)
            value = called(p, value, part, n, k, more ? pl_part(p, rest, 1) : NULL);
        if (!value)
            return NULL;
        rest = more ? pl_part(p, rest, 1) : rest;
    }
    return value;
}

static Atom *invoke(Pl *p, Atom *spec) {
    return chain(p, spec, NULL, NULL);
}

typedef struct Outer {
    const struct Outer *outer;
    void *object;
} Outer;
static Atom *result(Pl *, Atom *, Presentation, const Outer *, unsigned depth);

static Atom *kept(Pl *p, Atom *value) {
    if (!(value = atom_deep_copy(&p->run.scan->terms, value)))
        pl_exhausted();
    return value;
}
static Atom *constant(Pl *p, Name name) {
    return pl_term(p, "@", pl_symbol_atom(p, name));
}
/* The N keys, each with its value after it. */
static Atom *in_braces(Pl *p, Atom *const *parts, size_t n) {
    Atom *body = NULL;
    while (n--) {
        Atom *one = pl_term(p, ":", parts[2 * n], parts[2 * n + 1]);
        body = body ? pl_term(p, ",", one, body) : one;
    }
    return body ? pl_term(p, "{}", body) : pl_symbol_atom(p, "{}");
}
static Atom *dict(Pl *p, Atom **parts, size_t n) {
    pl_sort_active(p, parts, n, 2 * sizeof(*parts), false, false);
    Atom **fields = pl_raw(&p->scratch, (2 * n + 1) * sizeof(*fields));
    fields[0] = pl_symbol_atom(p, "py");
    for (size_t i = 0; i < n; ++i) {
        fields[2 * i + 1] = parts[2 * i + 1];
        fields[2 * i + 2] = parts[2 * i];
    }
    return pl_term_of(p, PL_DICT, fields, (uint32_t)(2 * n + 1));
}
static Atom *object(Pl *p, Atom *value, Presentation how, const Outer *outer, unsigned depth) {
    const Outer here = {outer, cetta_foreign_object_borrow(value)};
    for (const Outer *o = outer; o; o = o->outer)
        if (o->object == here.object) {
            pl_error(p, "representation_error", "cyclic_term", NULL);
            return NULL;
        }
    if (!p->python_form) {
        Atom *names = operation(p, "py:dict", NULL, 0), *exec = names ? builtin(p, "exec") : NULL;
        Atom *form = exec && operation(p, "py:call", (Atom *[]){exec, named(p, forms), names}, 3)
                         ? operation(p, "py:item", (Atom *[]){names, named(p, "form")}, 2) : NULL;
        if (!form)
            return NULL;
        if (!(p->python_form = atom_deep_copy(&p->db, form)))
            pl_exhausted();
    }
    Atom *form = operation(p, "py:call", (Atom *[]){p->python_form, value,
                                                    atom_bool(&p->scratch, how.objects),
                                                    atom_bool(&p->scratch, how.braces)}, 4);
    const Atom *known = form ? operation(p, "py:to-tuple", &form, 1) : NULL;
    if (!known)
        return NULL;
    Name word = known->expr.elems[0]->ground.sval;
    size_t n = known->expr.len - 1;
    if (!strcmp(word, "object"))
        return kept(p, value);
    if (!strcmp(word, "none"))
        return constant(p, "none");
    bool keyed = !strcmp(word, "dict"), tuple = !strcmp(word, "tuple");
    if ((keyed || tuple) && n >= PL_MAX_ARITY) {
        pl_error(p, "representation_error", "max_arity", NULL);
        return NULL;
    }
    Atom **parts = pl_raw(&p->scratch, (n + 1) * sizeof(*parts));
    for (size_t i = 0; i < n; ++i) {
        Presentation of = how;
        of.strings = how.strings && !(keyed && i % 2 == 0);
        if (!(parts[i] = result(p, known->expr.elems[i + 1], of, &here, depth + 1)))
            return NULL;
    }
    if (keyed)
        return dict(p, parts, n / 2);
    if (tuple) {
        Atom *minus = pl_symbol_atom(p, "-");
        return n ? pl_compose(p, minus, parts, (uint32_t)n)
                 : pl_nullary_atom(&p->run.scan->terms, minus);
    }
    if (!strcmp(word, "plain"))
        return parts[0];
    if (!strcmp(word, "fraction"))
        return pl_evaluated(p, pl_term(p, "rdiv", parts[0], parts[1]));
    if (!strcmp(word, "braces"))
        return in_braces(p, parts, n / 2);
    Atom *list = pl_atom_list(p, parts, n, NULL);
    return strcmp(word, "set") ? list : pl_term(p, "py_set", list);
}
static Atom *result(Pl *p, Atom *value, Presentation how, const Outer *outer, unsigned depth) {
    if (too_deep(p, depth))
        return NULL;
    if (pl_is_string(value)) {
        CettaText words = atom_string_text(value);
        return pl_text_atom(p, how.strings, words.bytes, words.len);
    }
    if (pl_is_number(value))
        return kept(p, value);
    if (value->kind == ATOM_GROUNDED && value->ground.gkind == GV_BOOL)
        return constant(p, value->ground.bval ? "true" : "false");
    if (cetta_foreign_object_borrow(value))
        return object(p, value, how, outer, depth);
    pl_error(p, "representation_error", "py_term", NULL);
    return NULL;
}

/* '$py_call'(+Call, -Answer, +Options) */
static bool py_call(Pl *p, const PlCall *call) {
    if (pl_is_cyclic(pl_ordered_image(p, call->args[0])))
        return pl_error(p, "representation_error", "cyclic_term", NULL);
    Presentation how = {0};
    PlListWalk walk = pl_walk_list(call->args[2]);
    Atom *option;
    Name name;
    for (Atom *v; (v = pl_next_option(p, &walk, &option, &name));) {
        bool as_dict = !strcmp(name, "py_dict_as");
        if (!strcmp(name, "py_object")) {
            if (!pl_switch(p, v, &how.objects))
                return false;
        } else if (as_dict || !strcmp(name, "py_string_as")) {
            bool other = pl_has(v, as_dict ? "{}" : "string", 0);
            if (v->kind != ATOM_SYMBOL)
                return pl_atom_type(p, "atom", v);
            if (!other && !pl_has(v, as_dict ? "dict" : "atom", 0))
                return pl_atom_domain(p, name, v);
            *(as_dict ? &how.braces : &how.strings) = other;
        }
    }
    Return k = {.origin = call->goal, .to = call->args[1], .how = how};
    Atom *answer = p->error ? NULL : chain(p, call->args[0], NULL, call->goal ? &k : NULL);
    if (k.wait) {
        p->run.asked = k.wait;
        return true;
    }
    Atom *value = answer ? result(p, answer, how, NULL, 0) : NULL;
    return value && meet(p, call->args[1], value);
}

bool pl_python_step(Pl *p, Goal *g) {
    Atom *args = g->work.remaining;
    bool more = args->kind == ATOM_EXPR;
    Request *r = (more ? args->expr.elems[0] : args)->ground.ptr;
    if (!pl_host_ready(p, &r->host)) {
        p->run.todo = g;
        return true;
    }
    p->context = "$py_call";
    p->context_arity = 3;
    ArenaMark before = arena_mark(&p->scratch);
    bool value_returned = r->outcome.kind == CETTA_CALL_VALUE && r->outcome.term;
    Atom *answer = pl_require_atom(atom_deep_copy(
        &p->scratch, r->outcome.term ? r->outcome.term : r->operation));
    arena_free(&r->store);
    r->owns = false;
    Return k = {.origin = g, .to = g->work.result, .how = r->how};
    bool ok = false;
    if (!r->accepted)
        pl_error(p, "existence_error", "python_environment", atom(p, "python"));
    else if (!value_returned)
        python_failure(p, "py:call", answer);
    else {
        if (more)
            answer = chain(p, args->expr.elems[1], answer, &k);
        if (k.wait) {
            p->run.todo = k.wait;
            ok = true;
        } else if (answer) {
            Atom *value = result(p, answer, k.how, NULL, 0);
            ok = value && meet(p, k.to, value);
        }
    }
    arena_reset(&p->scratch, before);
    return ok;
}
/* '$py_is_object'(@Term) */
static bool py_is_object(Pl *p, const PlCall *call) {
    return cetta_foreign_object_borrow(pl_value(p, call->args[0]));
}
const PlSignature pl_python_operations[] = {{"$py_call", 3, PL_PAUSES, .holds = py_call},
                                            {"$py_is_object", 1, PL_COMMAND, .holds = py_is_object},
                                            {0}};
