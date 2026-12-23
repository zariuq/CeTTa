#ifndef CETTA_PROLOG_CELLS_H
#define CETTA_PROLOG_CELLS_H

/* Immutable clause constants, including the shared fact body and
 * scalar leaves, carry PL_TEMPLATE_GROUND. Template variables use slots. */
enum { PL_TEMPLATE_NEW, PL_TEMPLATE_OPEN, PL_TEMPLATE_SHARED };
#define PL_TEMPLATE_GROUND UINT64_MAX
struct PlTerm {
    uint8_t tag;
    union {
        uint8_t locations; /* compound fields */
        uint8_t ever_watched; /* variable, conservative across rollback */
    };
    uint16_t slot_limit;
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
/* Only immutable scalar payloads can be installed in a flag slot. */
static inline void pl_replace_scalar(Term *slot, const Term *value) {
    *slot = *value;
}
/* Raw children retain the lexical variable, while arg follows a binding.
 * Only constructors may borrow a writable slot in an unpublished term. */
static inline Tag pl_tag(const Term *t) {
    return t->tag;
}
static inline unsigned pl_arity(const Term *t) {
    return t->arity;
}
static inline Atom *pl_leaf_atom(const Term *t) {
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
static inline uint64_t pl_compound_position(const Term *t) {
    return t->id;
}
static inline uint64_t pl_template_use(const Term *t) {
    return t->id;
}
static inline void pl_mark_template(Term *t, uint64_t usage) {
    t->id = usage;
}
/* A template compound first closes over a prefix of the clause's
 * variable inventory. For a prefix too large to record here the whole
 * inventory is an upper bound. A repeated node keeps its first limit. */
static inline void pl_finish_template(Term *t, bool ground, uint32_t limit) {
    pl_mark_template(t, ground ? PL_TEMPLATE_GROUND : PL_TEMPLATE_OPEN);
    t->slot_limit = ground ? 0 : limit < UINT16_MAX ? limit : UINT16_MAX;
}
static inline uint32_t pl_template_slot_limit(const Term *t, uint32_t all) {
    return t->slot_limit == UINT16_MAX ? all : t->slot_limit;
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
static inline Term **pl_reference_slot(Term *var) {
    return &var->ref;
}
/* Assign a fresh slot without adding a reversible search binding. */
static inline void pl_alias_fresh(Term *var, Term *image) {
    var->ref = image;
}
static inline bool has(Term *t, const char *name, unsigned arity) {
    return t->tag == FUNCTOR && t->arity == arity && t->name[0] == name[0] &&
           !strcmp(t->name, name);
}
/* Only the control spine is interpreted at entry. Its operands
 * remain terms until the corresponding instruction runs. */
static inline Op pl_exception_op(Name name, unsigned arity) {
    if (arity == 3 && !strcmp(name, "catch"))
        return CATCH_GOAL;
    return arity == 1 && !strcmp(name, "throw") ? THROW_GOAL : CALL;
}
static inline bool pl_concatenates(Name name, unsigned arity) {
    return arity == 3 && !strcmp(name, "atom_concat");
}
static inline bool pl_collects(Name name, unsigned arity) {
    return arity == 3 &&
           (!strcmp(name, "findall") || !strcmp(name, "bagof") || !strcmp(name, "setof"));
}
static inline bool pl_phrase_call(Name name, unsigned arity) {
    return (arity == 2 || arity == 3) && !strcmp(name, "phrase");
}
static inline Op pl_control_opcode(const Pl *p, Name name, unsigned arity) {
    if (arity == 2) {
        if (*name == ',' && !name[1])
            return BOTH;
        if (*name == ';' && !name[1])
            return EITHER;
        if (*name == '-' && !strcmp(name, "->"))
            return IF;
        if (*name == '*' && pl_swi(p) && !strcmp(name, "*->"))
            return SOFT_IF;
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
    return op == BOTH || op == EITHER || op == IF || op == SOFT_IF;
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
static inline bool pl_compound(const Term *t) {
    return t->arity || t->tag == PL_NULLARY;
}
static inline bool pl_callable(const Term *t) {
    return t->tag == FUNCTOR || t->tag == PL_NULLARY;
}
static inline bool file_name(Term *t) {
    return is_atom(t) && !strstr(t->name, "\xc0\x80");
}
static inline Term *arg(Term *t, unsigned i) {
    return deref(t->args[i]);
}
/* Replacing a mutable argument rewrites its own location. A field
 * introducing a variable is that variable's location. A second field
 * referring to the variable is independently replaceable. The first
 * eight flags fit in the term header. Wider terms store the rest
 * immediately after the argument vector. */
static inline size_t pl_field_bytes(unsigned n) {
    return n > 8 ? (n - 1) / 8 : 0;
}
static inline size_t pl_cell_bytes(unsigned n) {
    return sizeof(Term) + n * sizeof(Term *) + pl_field_bytes(n);
}
static inline uint8_t *pl_field_byte(Term *t, unsigned i) {
    return i < 8 ? &t->locations : (uint8_t *)(t->args + t->arity) + (i / 8 - 1);
}
static inline void pl_locate(Term *t, unsigned i) {
    *pl_field_byte(t, i) |= 1u << (i % 8);
}
static inline bool pl_is_location(Term *t, unsigned i) {
    return (*pl_field_byte(t, i) & (1u << (i % 8))) != 0;
}
/* Only clause syntax and its instances carry a slot limit. */
static inline bool pl_introduces_local(Term *parent, unsigned i) {
    return parent->slot_limit && pl_is_location(parent, i);
}
static inline Term *cell(Arena *pool, Tag kind, unsigned n) {
    Term *t = pl_alloc(pool, pl_cell_bytes(n));
    t->tag = kind;
    t->arity = n;
    /* A live compound records its position. Clause templates reuse
     * this word for the compiler's sharing classification instead. */
    if (n)
        t->id = pool->live_bytes;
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
/* Shared leaves retain the CeTTa value and its identity across term
 * copies. Machine integers can live directly in the scalar field. */
static inline Term *pl_owned_leaf(Pl *p, Atom *owned) {
    if (!owned)
        pl_exhausted();
    Tag tag;
    switch (owned->ground.gkind) {
    case GV_STRING: tag = PL_TEXT_STRING; break;
    case GV_BIGINT: tag = PL_BIGINT; break;
    case GV_FOREIGN:
    case GV_STRUCTURAL: tag = PL_OPAQUE; break;
    case GV_INT: return integer(p, owned->ground.ival);
    default: abort();
    }
    Term *t = cell(p->heap, tag, 0);
    t->text = owned;
    return t;
}
static inline int pl_opaque_compare(Atom *a, Atom *b) {
    if (a->ground.gkind != b->ground.gkind)
        return a->ground.gkind == GV_STRUCTURAL ? -1 : 1;
    if (a->ground.gkind == GV_STRUCTURAL)
        return atom_structural_compare(a, b);
    uintptr_t x = (uintptr_t)a->ground.ptr, y = (uintptr_t)b->ground.ptr;
    return (x > y) - (x < y);
}
static inline bool pl_held_leaf(Tag tag) {
    return tag == PL_TEXT_STRING || tag == PL_BIGINT || tag == PL_OPAQUE;
}
static inline Name pl_big_text(Term *x) {
    Name text = atom_bigint_cstr(pl_leaf_atom(x));
    if (!text)
        pl_exhausted();
    return text;
}
static inline Term *pl_string(Pl *p, Atom *text) {
    return pl_owned_leaf(p, atom_deep_copy(p->heap, text));
}
static inline Term *pl_named(Pl *p, Name interned, unsigned n) {
    Term *t = cell(p->heap, FUNCTOR, n);
    t->name = interned;
    return t;
}
/* Extra arguments extend the inner application under its qualifier.
 * A grammar supplies two list boundaries in the same way as call/3. */
static inline Term *pl_extend_arguments(Arena *pool, Term *plain, Term *const *args,
                                        unsigned extra) {
    if (pl_arity(plain) > PL_MAX_ARITY - extra)
        return NULL;
    Term *result = cell(pool, FUNCTOR, pl_arity(plain) + extra);
    result->name = pl_name(plain);
    pl_fill(result, 0, pl_children(plain), pl_arity(plain));
    pl_fill(result, pl_arity(plain), args, extra);
    return result;
}
static inline Term *pl_extend_call(Arena *pool, Term *plain, Term *call) {
    return pl_extend_arguments(pool, plain, pl_children(call) + 1, pl_arity(call) - 1);
}
static inline Term *functor(Pl *p, Name name, unsigned n) {
    return pl_named(p, intern(p, name), n);
}
static inline Term *atom(Pl *p, Name name) {
    return functor(p, name, 0);
}
/* In the SWI profile f and f() denote distinct data. Only a goal
 * position forgets this distinction when entering the predicate f/0. */
static inline Term *pl_application(Pl *p, Name name, unsigned arity) {
    Term *t = pl_named(p, name, arity);
    if (!arity)
        t->tag = PL_NULLARY;
    return t;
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
static inline bool pl_is_cell(Pl *p, Term *x) {
    return pl_tag(x) == FUNCTOR && pl_arity(x) == 2 && pl_name(x) == p->list_cons;
}
static inline bool pl_is_nil(Pl *p, Term *x) {
    return p->lists.nil_is_term ? pl_tag(x) == PL_NIL : has(x, "[]", 0);
}
static inline Term *nil(Pl *p) {
    Term *t = pl_named(p, p->list_nil, 0);
    if (p->lists.nil_is_term)
        t->tag = PL_NIL;
    return t;
}
#endif
