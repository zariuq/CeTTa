#ifndef CETTA_PROLOG_CELLS_H
#define CETTA_PROLOG_CELLS_H

#include <assert.h>

/* The closed parts of a clause, including the shared fact body and scalar
 * leaves, are PL_TEMPLATE_GROUND. Template variables use slots. An open
 * constructor has the symbol of its name above its use, once it was asked for. */
enum { PL_TEMPLATE_NEW, PL_TEMPLATE_OPEN, PL_TEMPLATE_SHARED, PL_TEMPLATE_USES = 3 };
#define PL_TEMPLATE_GROUND UINT64_MAX
#define PL_TEMPLATE_KEEPS (UINT64_C(1) << 63)
struct PlTerm {
    uint8_t tag;
    bool watched; /* something waits for the variable that this one stands for */
    union {
        uint16_t slot_limit; /* upper bound for a constructor */
        uint16_t occurrences; /* template variable, saturated at two */
    };
    uint32_t arity;
    uint64_t id; /* the age of a variable, or how a clause uses a constructor */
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
    slot->id = PL_TEMPLATE_NEW;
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
static inline uint64_t pl_template_use(const Term *t) {
    return t->id & PL_TEMPLATE_KEEPS ? PL_TEMPLATE_GROUND
           : t->tag == VARIABLE      ? t->id
                                     : t->id & PL_TEMPLATE_USES;
}
static inline void pl_mark_template(Term *t, uint64_t usage) {
    t->id = usage;
}
/* A closed part of a clause can keep the atom that it stands for. The atom
 * lives as long as the part does. */
static inline void pl_keep_atom(Term *t, const Atom *a) {
    t->id = PL_TEMPLATE_KEEPS | (uintptr_t)a >> 1;
}
static inline Atom *pl_kept_atom(const Term *t) {
    return t->id & PL_TEMPLATE_KEEPS && t->id != PL_TEMPLATE_GROUND
               ? (Atom *)(uintptr_t)(t->id << 1) : NULL;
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
/* The goal of a call without its module. */
static inline Term *pl_plain_goal(const Code *code) {
    return code->supply.kind == PL_SUPPLY_QUALIFIED ? raw_arg(code->term, 1) : code->term;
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
/* Assign a fresh slot without adding a reversible search binding. */
static inline void pl_alias_fresh(Term *var, Term *image) {
    var->ref = image;
}
static inline bool has(Term *t, const char *name, unsigned arity) {
    return t->tag == FUNCTOR && t->arity == arity && t->name[0] == name[0] &&
           !strcmp(t->name, name);
}
/* The first argument is passed on whole. Its initial unification
 * supplies a constructor test, while the call keeps its own slots. */
static inline Term *pl_first_shape(const Clause *c) {
    Term *eq = has(c->body, ",", 2) ? raw_arg(c->body, 0) : c->body;
    assert(c->body_key && has(eq, "=", 2));
    return raw_arg(eq, 1);
}
/* Only the control spine is interpreted at entry. Its operands
 * remain terms until the corresponding instruction runs. */
static inline Op pl_exception_op(Name name, unsigned arity) {
    if (arity == 3 && !strcmp(name, "catch"))
        return CATCH_GOAL;
    return arity == 1 && !strcmp(name, "throw") ? THROW_GOAL : CALL;
}
/* '$fold'(Value, Goal, Result, How) tells what the values of all answers come to. */
static inline bool pl_collects(const Pl *p, Name name, unsigned arity) {
    if (arity == 4)
        return pl_swi(p) && (!strcmp(name, "findall") || !strcmp(name, "$fold"));
    return arity == 3 &&
           (!strcmp(name, "findall") || !strcmp(name, "bagof") || !strcmp(name, "setof"));
}
/* A control expression nests to any depth on the right, and this deep on the left. */
enum { PL_LEFT_NESTING = 16384 };
/* ISO defines call/2 to call/8. SWI-Prolog takes any number of arguments. */
static inline bool pl_applies(const Pl *p, Name name, unsigned arity) {
    return arity >= 2 && (arity <= 8 || pl_swi(p)) && !strcmp(name, "call");
}
/* Grammars are the third part of ISO/IEC 13211. The strict profile has the first. */
static inline bool pl_phrase_call(const Pl *p, Name name, unsigned arity) {
    return (arity == 2 || arity == 3) && !p->strict && !strcmp(name, "phrase");
}
/* The goal that ends a body with $/0. */
#define PL_REST_END "$rest_end"
/* A construct stands for itself wherever a goal stands. If a program defines
 * one that SWI-Prolog lets it define, only call/N finds the definition. */
static inline Op pl_control_opcode(const Pl *p, Name name, unsigned arity) {
    if (arity == 2) {
        if (*name == ',' && !name[1])
            return BOTH;
        if ((*name == ';' || (*name == '|' && pl_swi(p))) && !name[1])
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
        if (*name == 'f' && (!strcmp(name, "fail") || !strcmp(name, "false")))
            return FAIL;
        if (*name == '$' && pl_swi(p))
            return !name[1] ? DETERMINE_REST : !strcmp(name, PL_REST_END) ? REST_END : CALL;
    } else if (arity == 1) {
        if (*name == 'c' && !strcmp(name, "call"))
            return META;
        if (*name == '\\' && !strcmp(name, "\\+"))
            return NEGATE;
        if (*name == '$' && !name[1] && pl_swi(p))
            return DETERMINE;
    }
    return CALL;
}
static inline bool pl_branch(Op op) {
    return op == BOTH || op == EITHER || op == IF || op == SOFT_IF;
}
/* A part of the body that it stands in, whatever module is named before it. */
static inline bool pl_in_place(Op op) {
    return pl_branch(op) || op == NEGATE || op == DETERMINE || op == CUT || op == SUCCEED ||
           op == FAIL || op == UNIFY || op == DETERMINE_REST;
}
/* A walk from link to link that can lead back to where it was. The place to
 * compare with moves on at distances that double, so this needs no table. */
typedef struct {
    const void *place;
    size_t left, lap;
} PlRound;
static inline bool pl_comes_back(PlRound *r, const void *to) {
    if (r->place == to)
        return true;
    if (!r->left--) {
        r->place = to;
        r->left = r->lap = 2 * r->lap + 1;
    }
    return false;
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
#define PL_DICT "C'dict'"
static inline bool pl_callable(const Term *t) {
    return t->tag == PL_NULLARY || (t->tag == FUNCTOR && (!t->arity || strcmp(t->name, PL_DICT)));
}
static inline bool file_name(Term *t) {
    return is_atom(t) && !strstr(t->name, "\xc0\x80");
}
static inline Term *arg(Term *t, unsigned i) {
    return deref(t->args[i]);
}
static inline size_t pl_cell_bytes(unsigned n) {
    return sizeof(Term) + n * sizeof(Term *);
}
static inline Term *cell(Arena *pool, Tag kind, unsigned n) {
    Term *t = pl_alloc(pool, pl_cell_bytes(n));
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
/* The floats of ISO have one zero. SWI-Prolog keeps the sign of IEEE 754. */
static inline double pl_signed(const Pl *p, double f) {
    return f == 0 && !pl_swi(p) ? 0 : f;
}
static inline Term *real(Pl *p, double f) {
    Term *t = cell(p->heap, REAL, 0);
    t->f = f;
    return t;
}
/* Shared leaves retain the CeTTa value and its identity across term
 * copies. An integer with a retained owner needs its atom as well as
 * its scalar value, as the spelling alone cannot stand for that owner. */
static inline Term *pl_owned_leaf(Pl *p, Atom *owned) {
    if (!owned)
        pl_exhausted();
    assert(owned->kind == ATOM_GROUNDED);
    Tag tag;
    switch (owned->ground.gkind) {
    case GV_STRING: tag = PL_TEXT_STRING; break;
    case GV_BIGINT: tag = PL_BIGINT; break;
    case GV_RATIONAL: tag = PL_FRACTION; break;
    case GV_FOREIGN:
    case GV_STRUCTURAL: tag = PL_OPAQUE; break;
    case GV_INT: {
        Term *number = integer(p, owned->ground.ival);
        if (owned->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID)
            pl_keep_atom(number, owned);
        return number;
    }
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
/* Exact numbers outside the machine range: large integers, fractions. */
static inline bool pl_exact_leaf(Tag tag) {
    return tag == PL_BIGINT || tag == PL_FRACTION;
}
static inline bool pl_number(Tag tag) {
    return tag == INTEGER || tag == REAL || pl_exact_leaf(tag);
}
static inline bool pl_held_leaf(Tag tag) {
    return tag == PL_TEXT_STRING || pl_exact_leaf(tag) || tag == PL_OPAQUE;
}
static inline Name pl_big_text(Term *x) {
    Atom *value = pl_leaf_atom(x);
    Name text = pl_tag(x) == PL_BIGINT ? atom_bigint_cstr(value) : atom_rational_cstr(value);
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
