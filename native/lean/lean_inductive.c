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
    /* A mark takes the place of a container where a constructor's type
     * mentions it. The families of the block stand for themselves. */
    LeanTerm name, prefix, mark, rec_name;
    const LeanDecl *decl;
    Telescope indices;
    Binding motive, major;
    Constructor *ctors;
    uint32_t count;
    LeanDecl *claim;
} Family;

/* A telescope while it is read. Types are evaluated in a typed context,
 * where conversion can ask for the type of a variable. The names stand for
 * the same variables in the recursors. The names of a copy are written
 * over when the original reads on. */
typedef struct {
    LeanTerm context, *names;
    uint32_t count, room;
} Scope;

/* Every occurrence of a container is replaced by a mark before anything
 * is read, and the block is checked in that form: a mark is a variable of
 * the container's type. What depends on more than this type, such as
 * a field that takes an earlier one for a list, is refused there. */
typedef struct {
    LeanKernel *k;
    Arena storage;
    TcTermMemo occurs, marked, ordinary;
    LeanBlock *source;
    LeanTerm levels, result_level, rec_levels;
    Telescope params, marks, motives, minors;
    struct { LeanTerm *names, *types; uint32_t count; } front;
    Family *families;
    uint32_t size, fresh;
    bool recursive, reflexive, impredicative, large, singleton;
    bool wave_mode;
    bool wave_mismatch;
    bool hidden_fam;
    bool hidden_rest;
    LeanTerm *ctor_field_levels;
    uint32_t ctor_cap;
} Inductive;

static void *allocate(Inductive *b, size_t count, size_t size) {
    if (!count) return NULL;
    void *p = arena_try_calloc(&b->storage, count, size);
    if (!p) lean_fail(b->k, LEAN_RESOURCE, "telescope");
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

/* A term beneath some names, with a variable for each of them. */
static LeanTerm captured(LeanKernel *k, const LeanTerm *names, uint32_t n, LeanTerm t) {
    if (t && n) t = lean_term(k, tc_binder_capture(k->terms, names, n, t));
    for (uint32_t i = 0; t && i < n; ++i) t = first(k, t);
    return t;
}

/* One rank map suffices for all prefixes. For a visible work bound
 * or trace, preserve the original order of capture and interning. */
static bool capture_types(LeanKernel *k, const LeanTerm *names, uint32_t count,
                          LeanTerm *domains, LeanTerm *body) {
    return tc_binder_capture_prefixes(k->terms, names, count, domains, body) ||
           lean_fail(k, LEAN_RESOURCE, "term allocation");
}

static LeanTerm abstract(Inductive *b, LeanTag op, Telescope tel, LeanTerm body) {
    LeanKernel *k = b->k;
    if (!tel.count || !body) return body;
    bool project = lean_project_fields(k);
    LeanTerm stack[16];
    LeanTerm *names = tel.count <= 8 ? stack : allocate(b, tel.count, (project ? 2 : 1) * sizeof(*names));
    if (!names) return 0;
    LeanTerm *types = project ? names + tel.count : NULL;
    for (uint32_t i = 0; i < tel.count; ++i) {
        names[i] = tel.items[i].var;
        if (types) types[i] = tel.items[i].type;
    }
    if (!types) body = captured(k, names, tel.count, body);
    else if (!capture_types(k, names, tel.count, types, &body)) return 0;
    for (uint32_t i = tel.count; body && i; --i) {
        LeanTerm type = types ? types[i-1] : captured(k, names, i-1, tel.items[i-1].type);
        body = type ? LEAN_NODE(k, op, type, bind_term(k, body)) : 0;
    }
    return body;
}

static bool enter(Inductive *b, Scope *s, LeanTerm domain, LeanTerm name) {
    LeanKernel *k = b->k;
    if (s->count == s->room) {
        uint32_t room = s->room < 16 ? 16 : 2*s->room;
        LeanTerm *names = room > s->room ? allocate(b, room, sizeof(*names)) : NULL;
        if (!names) return lean_fail(k, LEAN_RESOURCE, "telescope");
        if (s->count) memcpy(names, s->names, s->count*sizeof(*names));
        s->names = names;
        s->room = room;
    }
    s->names[s->count++] = name;
    s->context = extend(k, s->context, domain);
    return s->context != 0;
}

/* Go beneath the binders of a telescope that has been abstracted. */
static LeanTerm beneath(Inductive *b, Scope *s, Telescope tel, LeanTerm type) {
    for (uint32_t i = 0; i < tel.count; ++i) {
        if (!type || !enter(b, s, domain(b->k, type), tel.items[i].var)) return 0;
        type = body_of(b->k, type);
    }
    return type;
}

static LeanTerm named(Inductive *b, const Scope *s, LeanTerm t) {
    return t ? lean_term(b->k, tc_binder_instantiate(b->k->binder, t, s->names, s->count)) : 0;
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

static bool occurs(Inductive *b, LeanTerm term);

typedef struct {
    Inductive *b;
    LeanTerm term;
    bool out;
} IndBoolHop;

static void occurs_hop_run(void *ctx) {
    IndBoolHop *h = (IndBoolHop *)ctx;
    h->out = occurs(h->b, h->term);
}

static bool occurs(Inductive *b, LeanTerm term) {
    LeanKernel *k = b->k;
    if (!width(k, term)) return false;
    if (lean_stack_low(k)) {
        IndBoolHop hop = {b, term, true};
        return lean_stack_hop(k, occurs_hop_run, &hop) ? hop.out : true;
    }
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
        if (!tag(k, term))
            for (uint32_t i = 0; i < b->marks.count; ++i) found |= term == b->marks.items[i].var;
        for (uint32_t i = 1; !found && i < width(k, term); ++i) found = occurs(b, part(k, term, i));
    }
    lean_put(k, &b->occurs, term, found ? PRESENT : ABSENT);
    return found;
}

/* Inspect the original telescope before reduction can discard a field
 * argument. After opening the parameters each family has a fixed prefix,
 * unchanged beneath further binders. Stop at that whole prefix, leaving
 * every index and every enclosing expression subject to the same test. */
static bool uniform(Inductive *b, LeanTerm t);

static void uniform_hop_run(void *ctx) {
    IndBoolHop *h = (IndBoolHop *)ctx;
    h->out = uniform(h->b, h->term);
}

static bool uniform(Inductive *b, LeanTerm t) {
    LeanKernel *k = b->k;
    if (lean_stack_low(k)) {
        IndBoolHop hop = {b, t, false};
        return lean_stack_hop(k, uniform_hop_run, &hop) && hop.out;
    }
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

/* Lean keeps the names below this one for the auxiliary types of a nested
 * block. No type in a block mentions one. */
static bool reserved(LeanKernel *k, LeanTerm name) {
    while (name && first(k, name) != k->anonymous) name = first(k, name);
    return name && name == lean_name(k, "_nested");
}

static bool uses_reserved(Inductive *b, LeanTerm t);

static void uses_reserved_hop_run(void *ctx) {
    IndBoolHop *h = (IndBoolHop *)ctx;
    h->out = uses_reserved(h->b, h->term);
}

static bool uses_reserved(Inductive *b, LeanTerm t) {
    LeanKernel *k = b->k;
    if (!width(k, t) || tc_memo_get(&b->ordinary, t)) return false;
    if (lean_stack_low(k)) {
        IndBoolHop hop = {b, t, true};
        return lean_stack_hop(k, uses_reserved_hop_run, &hop) ? hop.out : true;
    }
    if (!lean_tick(k)) return true;
    LeanTag op = tag(k, t);
    if ((op == L_CONST || op == L_PROJ) && reserved(k, first(k, t))) return true;
    for (uint32_t i = op == L_PROJ ? 3 : 1; op != L_CONST && i < width(k, t); ++i)
        if (uses_reserved(b, part(k, t, i))) return true;
    lean_put(k, &b->ordinary, t, t);
    return false;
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
        if (!lean_agree(k, k->nil, type, plain)) break;
        type = plain;
    }
    return type;
}

/* Read the parameters, and answer with the type beneath them. The first
 * family names them, and every other type has to agree with it. */
static LeanTerm open_params(Inductive *b, Scope *s, LeanTerm type, bool initial) {
    LeanKernel *k = b->k;
    for (uint32_t i = 0; i < b->params.count; ++i) {
        type = lean_value(k, s->context, type);
        if (tag(k, type) != L_PI) return 0;
        Binding *p = &b->params.items[i];
        if (initial) *p = (Binding){local(b), local_domain(k, named(b, s, domain(k, type)))};
        else {
            LeanTerm expected = captured(k, s->names, i, p->type);
            if (!lean_agree(k, s->context, domain(k, type), expected)) return 0;
        }
        if (!enter(b, s, domain(k, type), p->var)) return 0;
        type = body_of(k, type);
    }
    return type;
}

static bool read_family(Inductive *b, Family *f, Scope s, LeanTerm type, uint32_t claimed) {
    LeanKernel *k = b->k;
    LeanTerm t = lean_value(k, s.context, type);
    size_t count = 0, capacity = 0;
    Binding *arguments = NULL;
    while (tag(k, t) == L_PI) {
        LeanTerm x = local(b), index = named(b, &s, domain(k, t));
        if (!lean_reserve(k, (void **)&arguments, &capacity, count+1, sizeof(*arguments)) ||
            !enter(b, &s, domain(k, t), x)) {
            free(arguments);
            return false;
        }
        arguments[count++] = (Binding){x, local_domain(k, index)};
        t = lean_value(k, s.context, body_of(k, t));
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
    if (b->size == b->source->recursors || d->kind != LD_FAMILY) return false;
    /* A field that the prefix mentions is a loose variable here. */
    if (lift(k, prefix, 1) != prefix) return false;
    /* With indices still to come the prefix denotes a family, e.g.
     * Forall₂ (R a) : List A → List B → Prop. Check it, as a function of
     * the block's parameters, against the container's remaining telescope. */
    LeanTerm closed = abstract(b, L_LAM, b->params, prefix);
    if (!closed || tc_locally_closed(k->terms, closed) != TC_DECIDED_ADMITTED) return false;
    /* A container joins the block, so its type cannot mention the block. */
    LeanTerm family = specialize(k, d, prefix);
    if (!family || occurs(b, family)) return false;
    LeanTerm type = abstract(b, L_PI, b->params, family);
    if (!lean_formation(k, type, NULL, NULL) || !lean_has_type(k, k->nil, closed, type)) return false;
    Family *f = &b->families[b->size++];
    f->name = d->name;
    f->prefix = prefix;
    f->mark = local(b);
    b->marks.items[b->marks.count++] = (Binding){f->mark, family};
    char suffix[32];
    snprintf(suffix, sizeof suffix, "rec_%u", b->size - b->source->families);
    f->rec_name = lean_suffix(k, b->families[0].name, suffix);
    Scope s = {.context=k->nil};
    type = beneath(b, &s, b->params, type);
    if (!type || !read_family(b, f, s, type, d->indices)) return false;
    f->count = width(k, d->ctors);
    f->ctors = allocate(b, f->count, sizeof(Constructor));
    if (f->count && !f->ctors) return false;
    for (uint32_t j = 0; j < f->count; ++j) f->ctors[j].name = part(k, d->ctors, j);
    return true;
}

/* A container of a mutual block brings along every member of the block,
 * at the same parameters and in the order of its declaration. */
static uint32_t add_container(Inductive *b, const LeanDecl *d, LeanTerm prefix) {
    LeanKernel *k = b->k;
    uint32_t count, family = 0;
    LeanTerm h = lean_spine(k, prefix, &count), members = d->members;
    for (uint32_t i = 0; i < width(k, members); ++i) {
        LeanTerm member = constant(k, part(k, members, i), second(k, h));
        for (uint32_t j = count; j; --j) member = app(k, member, lean_arg(k, prefix, j-1));
        d = lean_find(k, part(k, members, i));
        if (!d || !add_nested(b, d, member)) return 0;
        if (member == prefix) family = b->size;
    }
    return family;
}

/* Mark the containers in a constructor's type as it is written, from the
 * outside in and from left to right. This order numbers their recursors.
 * Evaluation can discard a container, which changes nothing here. One that
 * only evaluation uncovers has no mark and is no container, even if the
 * same one is written elsewhere. A container's own parameters are left to
 * the types of its constructors, which are read in turn. */
static LeanTerm mark_containers(Inductive *b, LeanTerm t) {
    LeanKernel *k = b->k;
    if (!occurs(b, t)) return k->status ? 0 : t;
    LeanTag op = tag(k, t);
    if (op == L_CONST) return t;
    LeanTerm known = tc_memo_get(&b->marked, t);
    if (known || !lean_tick(k)) return known;
    uint32_t n, size = width(k, t);
    LeanTerm h = lean_spine(k, t, &n);
    const LeanDecl *d = op == L_APP && tag(k, h) == L_CONST && !occurs(b, h) ? lean_find(k, first(k, h)) : NULL;
    if (d && d->kind == LD_FAMILY && n >= d->num_params) {
        LeanTerm prefix = t;
        for (uint32_t i = d->num_params; i < n; ++i) prefix = first(k, prefix);
        if (occurs(b, prefix)) {
            uint32_t family = b->source->families;
            while (family < b->size && b->families[family].prefix != prefix) ++family;
            if (family == b->size) family = add_container(b, d, prefix)-1;
            if (family >= b->size) return 0;
            LeanTerm marked = b->families[family].mark;
            for (uint32_t i = n-d->num_params; i; --i) marked = app(k, marked, lean_arg(k, t, i-1));
            return lean_put(k, &b->marked, t, marked) ? marked : 0;
        }
    }
    LeanTerm *parts = allocate(b, size, sizeof(LeanTerm));
    if (!parts) return 0;
    for (uint32_t i = 0; i < size; ++i) {
        bool name = !i || (op == L_PROJ && i < 3);
        parts[i] = name ? part(k, t, i) : mark_containers(b, part(k, t, i));
        if (!parts[i]) return 0;
    }
    LeanTerm marked = lean_vector(k, parts, size);
    return marked && lean_put(k, &b->marked, t, marked) ? marked : 0;
}

/* The family, one based, that a type belongs to with indices that do not
 * mention the block. */
static uint32_t target(Inductive *b, LeanTerm type) {
    LeanKernel *k = b->k;
    for (uint32_t i = 0; i < b->size; ++i) {
        LeanTerm t = type;
        uint32_t n = b->families[i].indices.count;
        for (; n && tag(k, t) == L_APP && !occurs(b, second(k, t)); --n) t = first(k, t);
        if (!n && t == b->families[i].mark) return i+1;
    }
    return 0;
}

/* The marked type of a field that mentions the block. */
static bool read_recursive(Inductive *b, Scope s, LeanTerm type, Recursive *out) {
    LeanKernel *k = b->k;
    LeanTerm t = lean_value(k, s.context, type);
    size_t count = 0, cap = 0;
    Binding *args = NULL;
    while (tag(k, t) == L_PI) {
        LeanTerm x = local(b), input = named(b, &s, domain(k, t));
        if (!input || occurs(b, input) ||
            !lean_reserve(k, (void **)&args, &cap, count+1, sizeof(Binding)) ||
            !enter(b, &s, domain(k, t), x)) {
            free(args);
            return false;
        }
        args[count++] = (Binding){x, local_domain(k, input)};
        t = lean_value(k, s.context, body_of(k, t));
    }
    if (count) {
        out->inputs.items = allocate(b, count, sizeof(Binding));
        if (!out->inputs.items) { free(args); return false; }
        memcpy(out->inputs.items, args, count*sizeof(Binding));
    }
    out->inputs.count = (uint32_t)count;
    free(args);
    out->target = named(b, &s, t);
    if (!out->target) return false;
    if (!occurs(b, out->target)) return !k->status;
    out->family = target(b, out->target);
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

/* A row of fresh names is ordered from the outermost field in.
 * The speculative reader needs the same occurrences without changing
 * the syntax. In that case each position supplies its own index. */
typedef struct {
    LeanKernel *kernel;
    const LeanTerm *names;
    uint32_t first, count;
    LeanTerm *reads;
} FieldImage;

static TcTerm supply_field(const void *view, uint32_t position) {
    const FieldImage *image = view;
    if (position >= image->first) image->reads[position - image->first] = 1;
    return image->names ? image->names[position] : var(image->kernel, image->count - 1 - position);
}

/* Read every syntactically free position, including under local
 * binders. Repeated reads set the same entry. A failed walk leaves
 * the entire declaration unpublished. The comparison theorem in
 * Machines/TelescopeDemand.lean relates these occurrences to the two fresh openings of the suffix. */
LeanTerm lean_field_image(LeanKernel *k, LeanTerm body, const LeanTerm *names,
                           uint32_t first, uint32_t count, LeanTerm *reads) {
    if (!body || first > count || (first < count && !reads)) return 0;
    FieldImage image = {k, names, first, count, reads};
    LeanTerm out;
    TcDecision status = tc_binder_substitute_projection(k->binder, body, count, supply_field, &image, &out);
    if (status == TC_DECIDED_NO_MEMORY) lean_fail(k, LEAN_RESOURCE, "constructor scope");
    return status == TC_DECIDED_ADMITTED ? out : 0;
}

static bool read_constructor(Inductive *b, uint32_t family, Constructor *c) {
    LeanKernel *k = b->k;
    Family *f = &b->families[family];
    bool generated = family >= b->source->families;
    LeanDecl *source = generated ? NULL : find_input(b, LD_CTOR, c->name);
    c->decl = source;
    const LeanDecl *d = generated ? lean_find(k, c->name) : source;
    if (!d || d->kind != LD_CTOR || d->family != f->name) return false;
    /* The type with names, and beneath its parameters in a context. */
    Scope own = {.context=k->nil};
    LeanTerm type, raw = 0;
    if (!generated) {
        if (d->params != k->parameters || d->num_params != b->params.count ||
            d->ordinal != (uint32_t)(c-f->ctors) || !lean_formation(k, d->type, NULL, NULL))
            return lean_fail(k, LEAN_REFUSE, "constructor type");
        raw = d->type;
        for (uint32_t i = 0; i < b->params.count; ++i) {
            if (tag(k, raw) != L_PI || occurs(b, domain(k, raw)))
                return lean_fail(k, LEAN_REFUSE, "constructor parameter domain");
            raw = body_of(k, raw);
        }
        raw = open_params(b, &own, d->type, false);
        type = named(b, &own, raw);
        if (!type) return lean_fail(k, LEAN_REFUSE, "constructor parameters");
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
    LeanTerm marked = type ? mark_containers(b, type) : 0;
    if (!marked) return lean_fail(k, LEAN_REFUSE, "nested occurrence");
    /* Without a mark in it the type has been checked. */
    Scope scope = own;
    LeanTerm rest = raw;
    if (generated || marked != type) {
        rest = abstract(b, L_PI, b->params, abstract(b, L_PI, b->marks, marked));
        if (!rest || !lean_formation(k, rest, NULL, NULL))
            return lean_fail(k, LEAN_REFUSE, "constructor of a nested type");
        scope = (Scope){.context=k->nil};
        rest = beneath(b, &scope, b->marks, beneath(b, &scope, b->params, rest));
        if (!rest) return false;
    }
    /* Count binders from the type, before allocating from any input count. */
    uint32_t n = 0;
    for (LeanTerm it = type; tag(k, it) == L_PI; it = body_of(k, it)) ++n;
    if (n != d->fields) return lean_fail(k, LEAN_REFUSE, "constructor field count");
    c->fields = (Telescope){allocate(b, n, sizeof(Binding)), n};
    c->recursive = allocate(b, n, sizeof(*c->recursive));
    LeanTerm *field_levels = source && n ? allocate(b, n, sizeof(LeanTerm)) : NULL;
    LeanTerm *field_uses = source && n ? allocate(b, n, sizeof(LeanTerm)) : NULL;
    if (source && n && (!field_levels || !field_uses)) return false;
    if (n && (!c->fields.items || !c->recursive)) return false;
    bool check_large = !k->version->declares_features && b->source->families == 1 &&
                       b->source->constructors == 1 && !lean_level_positive(k, b->result_level);
    /* Formation established a closed source. Its parameters are now
     * private names, leaving only the field binders to open. */
    bool project = source && n && !check_large && marked == type &&
                   lean_project_fields(k) && tc_indices_within(k->terms, type, 0);
    for (uint32_t i = 0; i < n; ++i) {
        LeanTerm written = domain(k, type), read = domain(k, rest), x = local(b);
        if (project && i) {
            written = lean_field_image(k, written, own.names + b->params.count, 0, i, field_uses);
            if (!written) return false;
        }
        c->fields.items[i] = (Binding){x, local_domain(k, written)};
        if (occurs(b, written)) {
            b->recursive = true;
            b->reflexive |= tag(k, written) == L_PI;
            if (!read_recursive(b, scope, read, c->recursive+i))
                return lean_fail(k, LEAN_REFUSE, "strict positivity");
        }
        LeanProof ty = 0;
        LeanTerm level = source ? lean_level_of(k, own.context, domain(k, raw), &ty)
                                : lean_level_of(k, scope.context, read, &ty);
        if (!level) return false;
        if (!b->impredicative && !lean_level_le(k, level, b->result_level))
            return lean_fail(k, LEAN_REFUSE, "constructor universe");
        if (source) {
            field_levels[i] = field_universe(k, ty);
            if (check_large && !lean_level_eq(k, level, k->zero)) {
                LeanTerm end = body_of(k, type);
                uint32_t depth = 0;
                while (tag(k, end) == L_PI) { end = body_of(k, end); ++depth; }
                bool forced = false;
                for (; tag(k, end) == L_APP; end = first(k, end))
                    forced |= second(k, end) == var(k, depth);
                if (!forced) b->large = false;
            }
            if (!enter(b, &own, domain(k, raw), x)) return false;
            raw = body_of(k, raw);
        }
        if (!enter(b, &scope, read, x)) return false;
        rest = body_of(k, rest);
        if (project) type = body_of(k, type);
        else {
            if (source) field_uses[i] = small(k, lean_open(k, type, x) != lean_open(k, type, local_name(k, 0)));
            type = lean_open(k, type, x);
        }
    }
    if (project) {
        /* The result indices can be the only use of a field. */
        type = lean_field_image(k, type, own.names + b->params.count, 0, n, field_uses);
        if (!type) return false;
        for (uint32_t i = 0; i < n; ++i) field_uses[i] = small(k, field_uses[i]);
    }
    c->result = type;
    if (source) {
        source->field_levels = lean_vector(k, field_levels, n);
        source->field_uses = lean_vector(k, field_uses, n);
    }
    if (target(b, named(b, &scope, rest)) != family + 1)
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
    return abstract(b, op, r->inputs, value);
}

static LeanTerm minor_type(Inductive *b, Family *f, Constructor *c) {
    LeanKernel *k = b->k;
    LeanTerm motive = indices(k, f->motive.var, c->result, f->indices.count);
    LeanTerm type = app(k, motive, apply(k, c->prefix, c->fields));
    for (uint32_t i = c->fields.count; i; --i) {
        Recursive *r = c->recursive+i-1;
        if (r->family) type = arrow(k, hypothesis(b, L_PI, r, c->fields.items[i-1].var), type);
    }
    return abstract(b, L_PI, c->fields, type);
}

/* Close a term over the parameters, motives and minor premises. They are
 * the same in front of the type and the rules of every recursor. */
static LeanTerm close(Inductive *b, LeanTag op, LeanTerm body) {
    LeanKernel *k = b->k;
    body = captured(k, b->front.names, b->front.count, body);
    for (uint32_t i = b->front.count; body && i; --i)
        body = LEAN_NODE(k, op, b->front.types[i-1], bind_term(k, body));
    return body;
}

static bool open_front(Inductive *b) {
    const Telescope parts[] = {b->params, b->motives, b->minors};
    uint64_t total = (uint64_t)b->params.count + b->motives.count + b->minors.count;
    if (total > UINT32_MAX) return lean_fail(b->k, LEAN_RESOURCE, "telescope");
    uint32_t n = (uint32_t)total, at = 0;
    b->front.names = allocate(b, n, sizeof(LeanTerm));
    b->front.types = allocate(b, n, sizeof(LeanTerm));
    b->front.count = n;
    if (n && (!b->front.names || !b->front.types)) return false;
    bool project = lean_project_fields(b->k);
    for (unsigned j = 0; j < 3; ++j)
        for (uint32_t i = 0; i < parts[j].count; ++i, ++at) {
            LeanTerm type = parts[j].items[i].type;
            b->front.types[at] = project ? type : captured(b->k, b->front.names, at, type);
            b->front.names[at] = parts[j].items[i].var;
            if (!b->front.types[at]) return false;
        }
    return !b->k->status && (!n || !project ||
        capture_types(b->k, b->front.names, n, b->front.types, NULL));
}

static LeanTerm close_equation(Inductive *b, Constructor *c, LeanTag op, LeanTerm body) {
    return close(b, op, abstract(b, op, c->fields, body));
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

/* A function of the indices and the proof or value, at this constructor.
 * Preserve the actual instance. A nested recursor can range over
 * List (Tree α), for example, while its sole parameter is α. */
static LeanTerm at_constructor(LeanKernel *k, LeanTerm fn, const Family *f, const Constructor *c) {
    return app(k, indices(k, fn, c->result, f->indices.count), apply(k, c->prefix, c->fields));
}

/* The motive belongs to this family regardless of export order. */
static LeanTerm equation_type(Inductive *b, Family *f, Constructor *c) {
    return close_equation(b, c, L_PI, at_constructor(b->k, f->motive.var, f, c));
}

static bool record_equation(Inductive *b, Family *f, Constructor *c, LeanEquation *eq) {
    LeanKernel *k = b->k;
    LeanTerm rec = constant(k, f->rec_name, b->rec_levels);
    rec = apply(k, apply(k, apply(k, rec, b->params), b->motives), b->minors);
    eq->lhs = close_equation(b, c, L_LAM, at_constructor(k, rec, f, c));
    eq->type = equation_type(b, f, c);
    return eq->lhs && eq->type && !k->status;
}

/* Elimination into every universe has a level parameter of its own. Lean
 * calls it u, or u_1 and so on if the block has that one already. */
static LeanTerm elimination_name(LeanKernel *k) {
    char label[16] = "u";
    for (uint32_t i = 1;; ++i) {
        LeanTerm name = lean_name(k, label);
        uint32_t j = 0, n = width(k, k->parameters);
        while (j < n && part(k, k->parameters, j) != name) ++j;
        if (j == n) return name;
        snprintf(label, sizeof label, "u_%u", i);
    }
}

/* What the families of a block declare must agree with each other and with
 * their types. A family that a nested occurrence adds has the projections and
 * the K of its container, and for the rest it is like the block. */
static bool same_declared(Inductive *b) {
    const LeanDecl *d = b->families[0].decl;
    const unsigned shared = LEAN_IMPREDICATIVE | LEAN_LARGE;
    for (uint32_t i = 1; i < b->source->families; ++i)
        if ((b->families[i].decl->features ^ d->features) & shared) return false;
    b->impredicative = d->features & LEAN_IMPREDICATIVE;
    b->large = d->features & LEAN_LARGE;
    b->singleton = d->features & LEAN_K;
    return !b->impredicative || lean_level_eq(b->k, b->result_level, b->k->zero);
}

static bool declared_features(Inductive *b) {
    LeanKernel *k = b->k;
    uint32_t total = 0;
    for (uint32_t i = 0; i < b->size; ++i) {
        const Family *f = b->families+i;
        bool added = i >= b->source->families;
        unsigned features = (added ? lean_find(k, f->name) : f->decl)->features;
        if (!(features & LEAN_K) != !b->singleton) return false;
        if ((features & LEAN_PROJECTIONS) && (f->count != 1 || f->indices.count || b->impredicative)) return false;
        if (!added && (features & LEAN_ETA) && (!(features & LEAN_PROJECTIONS) || b->recursive)) return false;
        total += f->count;
    }
    if (b->singleton && (b->size != 1 || total != 1 || b->families[0].ctors[0].fields.count ||
                         !lean_level_eq(k, b->result_level, k->zero))) return false;
    if (!b->large) return true;
    if (b->impredicative) return false;
    if (lean_level_positive(k, b->result_level)) return true;
    /* A proposition hides which constructor its proof has and what it holds.
     * Only one type with at most one constructor has neither to hide. */
    return b->size == 1 && (!total || (total == 1 && (b->singleton || (b->families[0].decl->features & LEAN_ETA))));
}

static bool recursors(Inductive *b) {
    LeanKernel *k = b->k;
    if (b->size != b->source->recursors) return lean_fail(k, LEAN_REFUSE, "recursor count");
    if (k->version->declares_features && !declared_features(b))
        return lean_fail(k, LEAN_REFUSE, "declared features");
    for (uint32_t i = 0; i < b->source->families; ++i) {
        LeanDecl *d = &b->source->decls[i];
        if (d->nested != b->size-b->source->families || d->recursive != b->recursive ||
            (!k->version->declares_features && d->reflexive != b->reflexive))
            return lean_fail(k, LEAN_REFUSE, "inductive flags");
    }
    uint32_t total = 0;
    for (uint32_t i = 0; i < b->size; ++i) {
        Family *f = b->families+i;
        f->claim = find_input(b, LD_REC, f->rec_name);
        if (!f->claim || total > UINT32_MAX - f->count) return lean_fail(k, LEAN_REFUSE, "recursor name");
        total += f->count;
    }
    if (!k->version->declares_features)
        b->singleton = b->size == 1 && lean_level_eq(k, b->result_level, k->zero) &&
            b->families[0].count == 1 && !b->families[0].ctors[0].fields.count;
    /* Without large elimination a declared recursor computes nothing. */
    bool computes = b->large || !k->version->declares_features;
    LeanTerm params = b->families[0].claim->params;
    if (width(k, params) != width(k, k->parameters) + b->large) return false;
    for (uint32_t j = 0; j < width(k, k->parameters); ++j)
        if (part(k, k->parameters, j) != part(k, params, j + b->large)) return false;
    if (b->large && part(k, params, 0) != elimination_name(k))
        return lean_fail(k, LEAN_REFUSE, "recursor universe");
    LeanTerm elim = b->large ? LEAN_NODE(k, L_PARAM, part(k, params, 0)) : k->zero;
    b->rec_levels = levels(b, params);
    b->motives = (Telescope){allocate(b, b->size, sizeof(Binding)), b->size};
    b->minors = (Telescope){allocate(b, total, sizeof(Binding)), total};
    if (k->status) return false;
    uint32_t minor = 0;
    for (uint32_t i = 0; i < b->size; ++i) {
        Family *f = b->families+i;
        LeanTerm domain = arrow(k, f->major.type, sort(k, elim));
        f->motive = (Binding){local(b), abstract(b, L_PI, f->indices, domain)};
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
    if (!open_front(b)) return false;
    for (uint32_t i = 0; i < b->size; ++i) {
        Family *f = b->families+i;
        LeanDecl *r = f->claim;
        if (r->params != params || r->members != b->source->decls[0].members ||
            r->num_params != b->params.count || r->indices != f->indices.count ||
            r->motives != b->size || r->minors != total || r->singleton != b->singleton ||
            r->rule_count != (computes ? f->count : 0)) return lean_fail(k, LEAN_REFUSE, "recursor metadata");
        LeanTerm body = app(k, apply(k, f->motive.var, f->indices), f->major.var);
        LeanTerm type = forall(k, f->major.var, f->major.type, body);
        type = close(b, L_PI, abstract(b, L_PI, f->indices, type));
        if (!type || type != r->type) return lean_fail(k, LEAN_REFUSE, "recursor type");
        for (uint32_t j = 0; j < r->rule_count; ++j) {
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

/* A mistake in the construction above would show in its types. The type
 * of a recursor is a type, and the right side of each equation has the type
 * that the recursor gives to the left side. */
static bool well_typed(Inductive *b) {
    LeanKernel *k = b->k;
    if (b->wave_mode) lean_reset_graph(k, b->families[0].claim->params);
    else lean_begin(k, b->families[0].claim->params);
    for (uint32_t i = 0; i < b->size; ++i) {
        Family *f = b->families+i;
        if (!lean_formation(k, f->claim->type, NULL, NULL)) return false;
        for (uint32_t j = 0; j < f->claim->rule_count; ++j)
            if (!lean_has_type(k, k->nil, f->claim->rules[j].value, equation_type(b, f, f->ctors+j))) return false;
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
        if (lean_find(k, name) || lean_quotient_name(k, name) ||
            (source->decls[i].kind != LD_REC && uses_reserved(b, source->decls[i].type)))
            return lean_fail(k, LEAN_REFUSE, "inductive name");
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
    b->marks.items = allocate(b, source->recursors - source->families, sizeof(Binding));
    if (k->status) return false;
    uint32_t total = 0;
    for (uint32_t i = 0; i < source->families; ++i) {
        LeanTerm name = part(k, d->members, i);
        LeanDecl *decl = find_input(b, LD_FAMILY, name);
        if (!decl || decl->members != d->members || decl->params != d->params ||
            decl->num_params != d->num_params || !lean_formation(k, decl->type, NULL, NULL))
            return lean_fail(k, LEAN_REFUSE, "inductive type");
        Scope s = {.context=k->nil};
        LeanTerm rest = open_params(b, &s, decl->type, i == 0);
        if (!rest) return lean_fail(k, LEAN_REFUSE, "inductive parameters");
        Family *f = &b->families[i];
        f->decl = f->claim = decl;
        f->name = name;
        f->mark = f->prefix = apply(k, constant(k, name, b->levels), b->params);
        f->rec_name = lean_suffix(k, name, "rec");
        if (!read_family(b, f, s, rest, decl->indices)) return lean_fail(k, LEAN_REFUSE, "family telescope");
        decl->level = b->result_level;
        f->count = width(k, decl->ctors);
        if (f->count > source->constructors-total) return false;
        total += f->count;
        f->ctors = allocate(b, f->count, sizeof(Constructor));
        if (k->status) return false;
        for (uint32_t j = 0; j < f->count; ++j) f->ctors[j].name = part(k, decl->ctors, j);
    }
    if (total != source->constructors) return lean_fail(k, LEAN_REFUSE, "constructor count");
    b->size = source->families;
    if (k->version->declares_features) {
        if (!same_declared(b)) return lean_fail(k, LEAN_REFUSE, "declared features");
    } else {
        b->impredicative = lean_level_eq(k, b->result_level, k->zero);
        b->large = lean_level_positive(k, b->result_level) || (b->size == 1 && total <= 1);
        for (uint32_t i = 0; i < source->families; ++i) {
            LeanDecl *decl = b->families[i].claim;
            if (width(k, decl->ctors) != 1) continue;
            decl->features = LEAN_PROJECTIONS | (decl->recursive || decl->indices ? 0 : LEAN_ETA);
        }
    }
    /* A block is simultaneous. Use its declared family order, followed
     * by each family's constructors and finally the full recursor list.
     * The export can permute all three arrays independently. */
    if (b->wave_mode) {
        b->hidden_fam = k->hidden;
        for (uint32_t i = 0; i < source->families; ++i) {
            const LeanDecl *want = b->families[i].decl;
            if (k->count >= k->capacity) { b->wave_mismatch = true; return lean_fail(k, LEAN_REFUSE, "wave inductive family cap"); }
            const LeanDecl *have = &k->decls[k->count];
            if (have->kind != LD_FAMILY || want->kind != LD_FAMILY ||
                have->name != want->name || have->params != want->params ||
                have->type != want->type || have->members != want->members ||
                have->ctors != want->ctors || have->level != want->level ||
                have->num_params != want->num_params || have->indices != want->indices ||
                have->nested != want->nested || have->features != want->features ||
                have->recursive != want->recursive || have->reflexive != want->reflexive ||
                have->singleton != want->singleton) {
                b->wave_mismatch = true;
                return lean_fail(k, LEAN_REFUSE, "wave inductive family mismatch");
            }
            ++k->count;
        }
    } else {
        for (uint32_t i = 0; i < source->families; ++i)
            if (!lean_install(k, b->families[i].decl)) return false;
    }
    /* The worklist grows when a field specializes an installed container. */
    for (uint32_t i = 0; i < b->size; ++i)
        for (uint32_t j = 0; j < b->families[i].count; ++j)
            if (!read_constructor(b, i, &b->families[i].ctors[j])) return false;
    /* Several predicates eliminate only into Prop. The families that nested
     * occurrences add count like those of a mutual block. */
    if (b->size > 1 && !k->version->declares_features) b->large = lean_level_positive(k, b->result_level);
    if (!recursors(b)) return false;
    if (b->wave_mode) {
        if (b->size != source->families) {
            b->wave_mismatch = true;
            return lean_fail(k, LEAN_REFUSE, "wave inductive worklist growth");
        }
        b->hidden_rest = k->hidden;
        uint32_t c_out = 0;
        for (uint32_t i = 0; i < source->families; ++i) {
            Family *f = b->families+i;
            for (uint32_t j = 0; j < f->count; ++j) {
                const LeanDecl *want = f->ctors[j].decl;
                if (k->count >= k->capacity) { b->wave_mismatch = true; return lean_fail(k, LEAN_REFUSE, "wave inductive ctor cap"); }
                const LeanDecl *have = &k->decls[k->count];
                if (have->kind != LD_CTOR || want->kind != LD_CTOR ||
                    have->name != want->name || have->params != want->params ||
                    have->type != want->type || have->family != want->family ||
                    have->num_params != want->num_params || have->fields != want->fields ||
                    have->ordinal != want->ordinal || have->field_uses != want->field_uses) {
                    b->wave_mismatch = true;
                    return lean_fail(k, LEAN_REFUSE, "wave inductive ctor mismatch");
                }
                if (b->ctor_field_levels) {
                    if (c_out >= b->ctor_cap) { b->wave_mismatch = true; return lean_fail(k, LEAN_REFUSE, "wave inductive ctor cap"); }
                    b->ctor_field_levels[c_out++] = want->field_levels;
                }
                ++k->count;
            }
        }
        for (uint32_t i = 0; i < b->size; ++i) {
            const LeanDecl *want = b->families[i].claim;
            if (k->count >= k->capacity) { b->wave_mismatch = true; return lean_fail(k, LEAN_REFUSE, "wave inductive rec cap"); }
            const LeanDecl *have = &k->decls[k->count];
            if (have->kind != LD_REC || want->kind != LD_REC ||
                have->name != want->name || have->params != want->params ||
                have->type != want->type || have->family != want->family ||
                have->members != want->members || have->num_params != want->num_params ||
                have->indices != want->indices || have->motives != want->motives ||
                have->minors != want->minors || have->singleton != want->singleton ||
                have->rule_count != want->rule_count) {
                b->wave_mismatch = true;
                return lean_fail(k, LEAN_REFUSE, "wave inductive rec mismatch");
            }
            for (uint32_t r = 0; r < want->rule_count; ++r) {
                if (have->rules[r].constructor != want->rules[r].constructor ||
                    have->rules[r].fields != want->rules[r].fields ||
                    have->rules[r].value != want->rules[r].value) {
                    b->wave_mismatch = true;
                    return lean_fail(k, LEAN_REFUSE, "wave inductive rule mismatch");
                }
            }
            ++k->count;
        }
        if (k->count != k->capacity) {
            b->wave_mismatch = true;
            return lean_fail(k, LEAN_REFUSE, "wave inductive width mismatch");
        }
    } else {
        for (uint32_t i = 0; i < source->families; ++i) {
            Family *f = b->families+i;
            for (uint32_t j = 0; j < f->count; ++j)
                if (!lean_install(k, f->ctors[j].decl)) return false;
        }
        for (uint32_t i = 0; i < b->size; ++i)
            if (!lean_install(k, b->families[i].claim)) return false;
    }
    return well_typed(b) || lean_fail(k, LEAN_DECLINE, "recursor typing");
}

static bool run_inductive(LeanKernel *k, LeanBlock *block, bool wave_mode,
                          bool *hidden_fam_out, bool *hidden_rest_out, bool *mismatch_out,
                          LeanTerm *ctor_field_levels_out, uint32_t ctor_cap) {
    Inductive b = {.k=k, .source=block, .wave_mode=wave_mode,
                   .ctor_field_levels=ctor_field_levels_out, .ctor_cap=ctor_cap};
    arena_init(&b.storage);
    bool ok = construct(&b);
    if (hidden_fam_out) *hidden_fam_out = b.hidden_fam;
    if (hidden_rest_out) *hidden_rest_out = b.hidden_rest;
    if (mismatch_out) *mismatch_out = b.wave_mismatch;
    free(b.occurs.slots);
    free(b.marked.slots);
    free(b.ordinary.slots);
    arena_free(&b.storage);
    return ok || lean_fail(k, LEAN_REFUSE, "inductive declaration");
}
bool lean_inductive(LeanKernel *k, LeanBlock *block) {
    return run_inductive(k, block, false, NULL, NULL, NULL, NULL, 0);
}
bool lean_inductive_wave(LeanKernel *k, LeanBlock *block, bool *hidden_fam_out,
                         bool *hidden_rest_out, bool *mismatch_out,
                         LeanTerm *ctor_field_levels_out, uint32_t ctor_cap) {
    return run_inductive(k, block, true, hidden_fam_out, hidden_rest_out, mismatch_out,
                         ctor_field_levels_out, ctor_cap);
}
