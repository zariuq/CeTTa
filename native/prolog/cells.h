#ifndef CETTA_PROLOG_CELLS_H
#define CETTA_PROLOG_CELLS_H

/* Immutable clause constants, including the shared fact body and
 * scalar leaves, carry PL_TEMPLATE_GROUND. Template variables use slots. */
enum { PL_TEMPLATE_NEW, PL_TEMPLATE_OPEN, PL_TEMPLATE_SHARED };
#define PL_TEMPLATE_GROUND UINT64_MAX
struct PlTerm {
    Tag tag;
    uint32_t arity;
    uint64_t id;
    union {
        Term *ref;
        int64_t i;
        double f;
        Atom *text;
        Name name;
    };
    Term *args[];
};

static inline Term *deref(Term *t) {
    while (t->tag == VARIABLE && t->ref)
        t = t->ref;
    return t;
}
/* Raw children retain the lexical variable, while arg follows a binding.
 * Only constructors may borrow a writable slot in an unpublished term. */
static inline Tag pl_tag(const Term *t) {
    return t->tag;
}
static inline unsigned pl_arity(const Term *t) {
    return t->arity;
}
static inline Atom *pl_string_value(const Term *t) {
    return t->text;
}
static inline Name pl_name(const Term *t) {
    return t->name;
}
static inline int64_t pl_i64(const Term *t) {
    return t->i;
}
static inline double pl_f64(const Term *t) {
    return t->f;
}
static inline uint64_t pl_variable_id(const Term *t) {
    return t->id;
}
static inline uint64_t pl_template_use(const Term *t) {
    return t->id;
}
static inline void pl_mark_template(Term *t, uint64_t usage) {
    t->id = usage;
}
static inline Term *raw_arg(const Term *t, unsigned i) {
    return t->args[i];
}
static inline Term **pl_arg_slot(Term *t, unsigned i) {
    return &t->args[i];
}
static inline Term *const *pl_children(const Term *t) {
    return t->args;
}
static inline void pl_fill(Term *t, unsigned start, Term *const *src, size_t count) {
    if (count)
        memcpy(t->args + start, src, count * sizeof(*src));
}
/* Identify fresh, unpublished variables belonging to one collection.
 * The whole group is discarded together, so no search binding is trailed. */
static inline void pl_alias_fresh(Term *var, Term *image) {
    var->ref = image;
}
static inline bool has(Term *t, const char *name, unsigned arity) {
    return t->tag == FUNCTOR && t->arity == arity && t->name[0] == name[0] &&
           !strcmp(t->name, name);
}
/* Only the control spine is interpreted at entry. Its operands
 * remain terms until the corresponding instruction runs. */
static inline Op pl_control_opcode(Name name, unsigned arity) {
    if (arity == 2) {
        if (*name == ',' && !name[1])
            return BOTH;
        if (*name == ';' && !name[1])
            return EITHER;
        if (*name == '-' && !strcmp(name, "->"))
            return IF;
    } else if (arity == 0) {
        if (*name == '!' && !name[1])
            return CUT;
        if (*name == 't' && !strcmp(name, "true"))
            return SUCCEED;
        if (*name == 'f' && !strcmp(name, "fail"))
            return FAIL;
    } else if (arity == 1) {
        if (*name == 'c' && !strcmp(name, "call"))
            return META;
        if (*name == '\\' && !strcmp(name, "\\+"))
            return NEGATE;
    }
    return CALL;
}
static inline bool pl_branch(Op op) {
    return op == BOTH || op == EITHER || op == IF;
}
static inline Op pl_binary_opcode(Name name) {
    switch (*name) {
    case '=':
        if (!name[1])
            return UNIFY;
        if (!strcmp(name, "=="))
            return IDENTICAL;
        if (!strcmp(name, "=:=") || !strcmp(name, "=\\=") || !strcmp(name, "=<"))
            return ARITHMETIC;
        break;
    case '<':
        if (!name[1])
            return ARITHMETIC;
        break;
    case '>':
        if (!name[1] || !strcmp(name, ">="))
            return ARITHMETIC;
        break;
    case 'i':
        if (!strcmp(name, "is"))
            return ARITHMETIC;
        break;
    case '\\':
        if (!strcmp(name, "\\="))
            return REFUTE_UNIFY;
        if (!strcmp(name, "\\=="))
            return DISTINCT;
        break;
    case 'u':
        if (!strcmp(name, "unify_with_occurs_check"))
            return CHECK_UNIFY;
        break;
    case 'c':
        if (!strcmp(name, "copy_term"))
            return COPY_TERM;
        break;
    }
    return CALL;
}
static inline bool is_atom(Term *t) {
    return t->tag == FUNCTOR && !t->arity;
}
static inline bool file_name(Term *t) {
    return is_atom(t) && !strstr(t->name, "\xc0\x80");
}
static inline Term *arg(Term *t, unsigned i) {
    return deref(t->args[i]);
}
static inline Term *cell(Arena *pool, Tag kind, unsigned n) {
    Term *t = pl_alloc(pool, sizeof(*t) + n * sizeof(Term *));
    t->tag = kind;
    t->arity = n;
    return t;
}
static inline Term *pl_constant(Pl *p, Name name) {
    Term *t = cell(&p->db, FUNCTOR, 0);
    t->name = intern(p, name);
    t->id = PL_TEMPLATE_GROUND;
    return t;
}
static inline Term *variable(Pl *p) {
    Term *t = cell(p->heap, VARIABLE, 0);
    t->id = ++p->serial;
    return t;
}
static inline Term *integer(Pl *p, int64_t i) {
    Term *t = cell(p->heap, INTEGER, 0);
    t->i = i;
    return t;
}
static inline Term *real(Pl *p, double f) {
    Term *t = cell(p->heap, REAL, 0);
    t->f = f;
    return t;
}
/* A native string is a CeTTa string leaf. Its bytes and length survive
 * embedded zeroes, and a string never has the identity of an atom. */
static inline Term *pl_string_leaf(Pl *p, Atom *owned) {
    if (!owned)
        pl_exhausted();
    Term *t = cell(p->heap, PL_TEXT_STRING, 0);
    t->text = owned;
    return t;
}
static inline Term *pl_string(Pl *p, Atom *text) {
    return pl_string_leaf(p, atom_deep_copy(p->heap, text));
}
static inline Term *pl_named(Pl *p, Name interned, unsigned n) {
    Term *t = cell(p->heap, FUNCTOR, n);
    t->name = interned;
    return t;
}
static inline Term *functor(Pl *p, Name name, unsigned n) {
    return pl_named(p, intern(p, name), n);
}
static inline Term *atom(Pl *p, Name name) {
    return functor(p, name, 0);
}
static inline Term *unary(Pl *p, Name name, Term *x) {
    Term *t = functor(p, name, 1);
    t->args[0] = x;
    return t;
}
static inline Term *binary(Pl *p, Name name, Term *x, Term *y) {
    Term *t = functor(p, name, 2);
    t->args[0] = x;
    t->args[1] = y;
    return t;
}
static inline Term *cons(Pl *p, Term *x, Term *y) {
    Term *t = cell(p->heap, FUNCTOR, 2);
    t->name = p->list_cons;
    t->args[0] = x;
    t->args[1] = y;
    return t;
}
static inline Term *nil(Pl *p) {
    return pl_named(p, symbol_bytes(p->symbols, p->lists.nil), 0);
}
#endif
