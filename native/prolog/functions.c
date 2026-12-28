#include "activation.h"
#include "prepared_pure_native.h"

/* Calls that are functions.
 *
 * What is known of such a call goes in, the arguments that it leaves open come out,
 * and it has one answer or none. Nothing of the search has to be kept while it runs.
 * So its clauses can be compiled by the generator that the other dialects use for
 * their equations, and the search gets the answer in one step.
 *
 * The clauses are tried in their order. Where one fits and no cut commits to it, the
 * later ones are refuted before its body goes on: one of them could have another
 * answer. Their heads and first tests do that, or a call after these that fits no
 * clause of its predicate. Whatever a run can't decide makes it decline: an
 * error, a number that is no machine word, a goal that is not compiled, a second
 * answer. Until then it has changed nothing. Search can resume at the
 * last clause if the earlier ones were all rejected, otherwise from
 * the beginning of the current piece. A final recursive call can pass
 * independently constructed results to the search, each with its own
 * unobserved position where construction can continue.
 *
 * An input can have parts that a run hands on but can't look at: a variable without a
 * value, a number that is no machine word, a term that the program can assign. The
 * answer then holds for whatever they are or become.
 *
 * A goal of a condition, or before a cut, is asked for its first answer only. Then
 * the later clauses need no refutation, and a failure lets the next clause go on.
 *
 * Where somebody sees whether a call leaves alternatives, it is compiled so that the
 * run also tells whether the search would have left one. They all fail, so one that
 * does stands for them. */

enum {
    /* So many calls run in the search before a predicate is compiled, and each time that
     * it has changed since, twice as many. */
    WARM_CALLS = 256,
    MOST_CHANGES = 16,
    MOST_VERSIONS = 64,
    MOST_CLAUSES = 16,
    MOST_CODE = 4096,
    MOST_REGISTERS = 1024,
    MOST_PARTS = 256, /* of a term in the text of a clause */
    MOST_GOALS = 1024, MOST_NESTED = 64, /* in a clause */
    MOST_NAMES = 128,
    MOST_BUILT = 1 << 19, /* bytes */
    SHORT_LOOK = 32 /* so many parts of a head the search looks at, see refuted() */
};
/* No symbol of a program has these numbers. */
enum { NO_ANSWER = UINT32_MAX, EMPTY_LIST = UINT32_MAX - 1 };
/* A pending choice and a place to resume after a decline can both be
 * observed in one run. Only success publishes the former. */
enum { VISIBLE_CHOICE, FINAL_CLAUSE };
_Static_assert((unsigned)FINAL_CLAUSE < PPN_MARK_SLOTS, "separate choice and resume marks");

/* A predicate, with the arguments that are its RESULTS. */
typedef struct {
    Pred *pred;
    uint32_t results;
    bool first; /* only the first answer counts */
    bool told;  /* whoever calls it goes on when it has none */
    bool seen;  /* somebody sees whether it leaves alternatives */
} Version;

/* What is known of a clause's variables at a place of its text. Variables that were
 * unified before either had a value are the SAME one from then on. */
typedef struct {
    uint32_t same;
    bool known, lost; /* LOST: only some of the ways to this place give it a value */
    PpnOperand value;
} Slot;
typedef struct {
    Slot *slots;
    uint32_t count;
} Known;

/* Jumps to a place that comes later in the code. */
typedef struct Jump {
    struct Jump *next;
    uint32_t from;
} Jump;
typedef struct {
    Jump *jumps;
} Label;

/* What the ENTRY of a goal's name meant: a predicate that fits, or NULL. */
typedef struct {
    const Pred *entry, *meant;
    bool argument; /* the goal is the argument of a call */
    bool primitive; /* a test whose name can be redefined */
} Meaning;

typedef struct {
    Pl *p;
    PpnView view;
    Version *versions;
    Meaning *names;
    uint32_t count, name_count;
    /* of the version and the clause that are compiled now */
    const Version *now;
    const Clause *clause;
    uint32_t registers;
    Label none;     /* the call has no answer */
    bool undecided; /* later clauses are still to be tried or refuted */
    bool dead;      /* no way leads to this place */
    bool failed;    /* something is too large */
    bool returns;   /* a run comes back from a last call, which the search doesn't */
    bool extends;   /* a self-call can fill positions of the result */
    bool ground_inputs; /* required by a test on a value obtained in the run */
    bool refutes; /* a later alternative is excluded by inspecting an input */
    bool last_mark; /* only the outer entry can certify a remaining clause */
} Lowering;

/* What the place of a goal asks of it. */
typedef struct {
    bool first; /* only its first answer counts */
    bool inner; /* a cut concerns a condition or a call, not the clause */
    bool last;  /* the clause ends with it */
    bool tail;  /* and nothing is left to do after it */
    bool seen;   /* the alternatives that it leaves are seen */
    bool branch; /* whether the run comes here is decided within the clause */
} Place;

static void emit(Lowering *l, PpnCode code) {
    PpnView *v = &l->view;
    if (l->dead || l->failed)
        return;
    if (v->code_len == MOST_CODE) {
        l->failed = true;
        return;
    }
    v->code[v->code_len++] = code;
    l->dead = code.kind == PPN_JUMP || code.kind == PPN_TAIL_CALL || code.kind == PPN_RETURN ||
              code.kind == PPN_FAIL || code.kind == PPN_DECLINE;
}
static void emit_to(Lowering *l, PpnCode code, Label *to) {
    if (l->dead || l->failed)
        return;
    Jump *j = pl_raw(&l->p->scratch, sizeof(*j));
    *j = (Jump){to->jumps, (uint32_t)l->view.code_len};
    to->jumps = j;
    emit(l, code);
}
static void jump(Lowering *l, Label *to) {
    emit_to(l, (PpnCode){.kind = PPN_JUMP}, to);
}
static void place(Lowering *l, Label *here) {
    for (Jump *j = here->jumps; j && !l->failed; j = j->next) {
        l->view.code[j->from].target = (uint32_t)l->view.code_len;
        l->dead = false;
    }
    here->jumps = NULL;
}
static void decline(Lowering *l) {
    emit(l, (PpnCode){.kind = PPN_DECLINE});
}
static uint32_t fresh(Lowering *l) {
    if (l->registers == MOST_REGISTERS) {
        l->failed = true;
        return 0;
    }
    return l->registers++;
}

static PpnOperand whole(int64_t value) {
    return (PpnOperand){.literal = true, .literal_type = PPN_TYPE_INT, .value = value};
}
static PpnOperand truth(bool value) {
    return (PpnOperand){.literal = true, .literal_type = PPN_TYPE_BOOL, .value = value};
}
static PpnOperand symbol(uint32_t id) {
    return (PpnOperand){.literal = true, .literal_type = PPN_TYPE_TERM,
                        .value = (int64_t)ppn_word_from_symbol(id)};
}
static PpnOperand in(uint32_t reg) {
    return (PpnOperand){.reg = reg};
}
static bool holds(PpnOp op, int64_t a, int64_t b) {
    switch (op) {
    case PPN_LT: return a < b;
    case PPN_GT: return a > b;
    case PPN_LE: return a <= b;
    case PPN_GE: return a >= b;
    default: return a == b;
    }
}
/* The run goes on at NO unless A OP B. */
static void test(Lowering *l, PpnOp op, PpnOperand a, PpnOperand b, Label *no) {
    if (a.literal && b.literal) {
        if (a.literal_type != b.literal_type || !holds(op, a.value, b.value))
            jump(l, no);
        return;
    }
    emit_to(l, (PpnCode){.kind = PPN_BRANCH_BINARY, .op = op, .a = a, .b = b}, no);
}
static void differ(Lowering *l, PpnOp op, PpnOperand a, PpnOperand b, Label *no) {
    Label yes = {0};
    test(l, op, a, b, &yes);
    jump(l, no);
    place(l, &yes);
}
static void equal(Lowering *l, PpnOperand a, PpnOperand b, Label *no) {
    test(l, PPN_SAME, a, b, no);
}

/* A name or a number. */
static bool constant(Lowering *l, Term *t, PpnOperand *out) {
    if (pl_tag(t) == INTEGER) {
        Atom *held = pl_kept_atom(t);
        if (held && !atom_is_plain_integer(held))
            return false;
        *out = whole(pl_i64(t));
        return pl_i64(t) >= PPN_INT_WORD_MIN && pl_i64(t) <= PPN_INT_WORD_MAX;
    }
    if (pl_is_nil(l->p, t)) {
        *out = symbol(EMPTY_LIST);
        return true;
    }
    if (!is_atom(t))
        return false;
    *out = symbol(pl_name_symbol(l->p, pl_name(t)));
    return true;
}
static uint32_t constructor(Lowering *l, Term *t) {
    return pl_is_cell(l->p, t) ? l->p->lists.cell : pl_name_symbol(l->p, pl_name(t));
}
static bool compound(const Term *t) {
    return pl_tag(t) == FUNCTOR && pl_arity(t);
}
/* Equations construct closed values. An unknown write target can use
 * such a value after its constructor acquires locations. */
static bool assignable(const Lowering *l, const Term *t) {
    return pl_assigned_before(l->p, pl_assigned_by_now(l->p), pl_name(t), pl_arity(t), false);
}

static Known variables(Lowering *l, const Clause *c) {
    Known w = {pl_alloc(&l->p->scratch, ((size_t)c->slots + 1) * sizeof(Slot)), c->slots};
    for (uint32_t i = 0; i < w.count; ++i)
        w.slots[i].same = i;
    return w;
}
static Known another_way(Lowering *l, const Known *w) {
    Known copy = {pl_raw(&l->p->scratch, ((size_t)w->count + 1) * sizeof(Slot)), w->count};
    memcpy(copy.slots, w->slots, w->count * sizeof(Slot));
    return copy;
}
static Slot *slot(Known *w, uint32_t v) {
    while (w->slots[v].same != v)
        v = w->slots[v].same;
    return &w->slots[v];
}
static Slot *variable_slot(Known *w, const Term *t) {
    return slot(w, (uint32_t)pl_variable_id(t));
}
static void define(Slot *s, PpnOperand value) {
    s->known = true;
    s->value = value;
}

/* The value of T, if all its variables are known. */
static bool value_of(Lowering *l, Known *w, Term *t, PpnOperand *out, unsigned *parts) {
    if (!*parts)
        return false;
    --*parts;
    if (pl_tag(t) == VARIABLE) {
        const Slot *s = variable_slot(w, t);
        *out = s->value;
        return s->known;
    }
    if (!compound(t))
        return constant(l, t, out);
    uint32_t n = pl_arity(t);
    if (n >= *parts || assignable(l, t))
        return false;
    PpnOperand *all = pl_raw(&l->p->scratch, ((size_t)n + 1) * sizeof(*all));
    all[0] = symbol(constructor(l, t));
    for (uint32_t i = 0; i < n; ++i)
        if (!value_of(l, w, raw_arg(t, i), &all[i + 1], parts))
            return false;
    PpnView *v = &l->view;
    if (v->arg_len + n + 1 > MOST_CODE) {
        l->failed = true;
        return false;
    }
    memcpy(v->args + v->arg_len, all, ((size_t)n + 1) * sizeof(*all));
    *out = in(fresh(l));
    emit(l, (PpnCode){.kind = PPN_BUILD, .dst = out->reg, .first_arg = (uint32_t)v->arg_len,
                      .argc = n + 1});
    v->arg_len += n + 1;
    return true;
}
static bool closed_value(Lowering *l, Known *w, Term *t, PpnOperand *out) {
    unsigned parts = MOST_PARTS;
    return value_of(l, w, t, out, &parts);
}

/* X against a PATTERN that is no variable. Its new variables get values. */
static void match_parts(Lowering *l, Known *w, PpnOperand x, Term *pattern, Label *no) {
    typedef struct {
        Term *pattern;
        uint32_t source;
    } Part;
    Part todo[PPN_MATCH_REGISTERS];
    uint32_t n = 1, loaded = 1;
    bool ok = true;
    PpnView *v = &l->view;
    PpnCode code = {.kind = PPN_MATCH, .a = x, .first_op = (uint32_t)v->match_op_len};
    todo[0] = (Part){pattern, 0};
    while (ok && n) {
        Part part = todo[--n];
        PpnMatchOp op = {.source = part.source};
        if (v->match_op_len + 2 > MOST_CODE) {
            l->failed = true;
            return;
        }
        if (compound(part.pattern)) {
            uint32_t length = pl_arity(part.pattern) + 1;
            if (loaded + length > PPN_MATCH_REGISTERS || assignable(l, part.pattern)) {
                ok = false;
                break;
            }
            op.kind = PPN_MATCH_EXPR;
            op.operand = loaded;
            op.length = length;
            v->match_ops[v->match_op_len++] = op;
            v->match_ops[v->match_op_len++] =
                (PpnMatchOp){.kind = PPN_MATCH_ATOM, .source = loaded,
                             .literal = symbol(constructor(l, part.pattern))};
            for (uint32_t i = length - 1; i; --i)
                todo[n++] = (Part){raw_arg(part.pattern, i - 1), loaded + i};
            loaded += length;
            continue;
        }
        Slot *s = pl_tag(part.pattern) == VARIABLE ? variable_slot(w, part.pattern) : NULL;
        if (s && s->lost)
            ok = false;
        else if (s && !s->known) {
            op.kind = PPN_MATCH_BIND;
            op.operand = fresh(l);
            define(s, in(op.operand));
        } else if (s && !s->value.literal) {
            op.kind = PPN_MATCH_SAME;
            op.operand = s->value.reg;
        } else {
            op.kind = PPN_MATCH_ATOM;
            if (s)
                op.literal = s->value;
            else
                ok = constant(l, part.pattern, &op.literal);
        }
        v->match_ops[v->match_op_len++] = op;
    }
    if (!ok) {
        decline(l);
        return;
    }
    code.op_count = (uint32_t)v->match_op_len - code.first_op;
    emit_to(l, code, no);
}
static void match(Lowering *l, Known *w, PpnOperand x, Term *pattern, Label *no) {
    PpnOperand known;
    if (pl_tag(pattern) == VARIABLE) {
        Slot *s = variable_slot(w, pattern);
        if (s->lost)
            decline(l);
        else if (s->known)
            equal(l, x, s->value, no);
        else
            define(s, x);
    } else if (compound(pattern)) {
        if (x.literal)
            jump(l, no);
        else
            match_parts(l, w, x, pattern, no);
    } else if (constant(l, pattern, &known))
        equal(l, x, known, no);
    else
        decline(l);
}
static void unite(Lowering *l, Known *w, Term *a, Term *b, Label *no, unsigned *parts) {
    if (l->dead)
        return;
    if (!*parts) {
        decline(l);
        return;
    }
    --*parts;
    if (pl_tag(a) != VARIABLE && pl_tag(b) == VARIABLE) {
        Term *t = a;
        a = b;
        b = t;
    }
    if (pl_tag(a) == VARIABLE) {
        Slot *s = variable_slot(w, a), *other = pl_tag(b) == VARIABLE ? variable_slot(w, b) : NULL;
        PpnOperand value;
        if (s->lost || (other && other->lost))
            decline(l);
        else if (s->known)
            match(l, w, s->value, b, no);
        else if (other && !other->known) {
            if (s != other)
                s->same = other->same;
        } else if (closed_value(l, w, b, &value))
            define(s, value);
        else
            decline(l);
        return;
    }
    if (compound(a) && compound(b)) {
        if (pl_arity(a) != pl_arity(b) || constructor(l, a) != constructor(l, b))
            jump(l, no);
        else
            for (unsigned i = 0; i < pl_arity(a); ++i)
                unite(l, w, raw_arg(a, i), raw_arg(b, i), no, parts);
        return;
    }
    PpnOperand x, y;
    if (compound(a) || compound(b)) {
        if (constant(l, compound(a) ? b : a, &x))
            jump(l, no);
        else
            decline(l);
    } else if (constant(l, a, &x) && constant(l, b, &y))
        equal(l, x, y, no);
    else
        decline(l);
}

/* The number that E is. A register can still hold something else, which the
 * instruction that reads it finds out. */
static bool number(Lowering *l, Known *w, Term *e, PpnOperand *out, unsigned *parts) {
    static const struct {
        const char *name;
        PpnOp op;
    } binary[] = {{"+", PPN_ADD}, {"-", PPN_SUB}, {"*", PPN_MUL}, {"mod", PPN_FMOD}, {"rem", PPN_REM}};
    if (!*parts)
        return false;
    --*parts;
    if (pl_tag(e) == INTEGER) {
        *out = whole(pl_i64(e));
        return true;
    }
    if (pl_tag(e) == VARIABLE) {
        const Slot *s = variable_slot(w, e);
        *out = s->value;
        return s->known && !(s->value.literal && s->value.literal_type != PPN_TYPE_INT);
    }
    PpnOperand a, b;
    if (has(e, "-", 1) || has(e, "+", 1)) {
        if (!number(l, w, raw_arg(e, 0), &b, parts))
            return false;
        *out = in(fresh(l));
        emit(l, (PpnCode){.kind = PPN_BINARY, .op = has(e, "-", 1) ? PPN_SUB : PPN_ADD,
                          .dst = out->reg, .a = whole(0), .b = b});
        return true;
    }
    if (pl_tag(e) != FUNCTOR || pl_arity(e) != 2)
        return false;
    bool least = has(e, "min", 2);
    if (least || has(e, "max", 2)) {
        if (!number(l, w, raw_arg(e, 0), &a, parts) || !number(l, w, raw_arg(e, 1), &b, parts))
            return false;
        Label other = {0}, end = {0};
        *out = in(fresh(l));
        test(l, least ? PPN_LE : PPN_GE, a, b, &other);
        emit(l, (PpnCode){.kind = PPN_MOVE, .dst = out->reg, .a = a});
        jump(l, &end);
        place(l, &other);
        emit(l, (PpnCode){.kind = PPN_MOVE, .dst = out->reg, .a = b});
        place(l, &end);
        return true;
    }
    for (size_t i = 0; i < sizeof(binary) / sizeof(*binary); ++i) {
        if (!has(e, binary[i].name, 2))
            continue;
        if (!number(l, w, raw_arg(e, 0), &a, parts) || !number(l, w, raw_arg(e, 1), &b, parts))
            return false;
        /* The generated code divides by constants only. */
        if (!b.literal && (binary[i].op == PPN_FMOD || binary[i].op == PPN_REM))
            return false;
        *out = in(fresh(l));
        emit(l, (PpnCode){.kind = PPN_BINARY, .op = binary[i].op, .dst = out->reg, .a = a, .b = b});
        return true;
    }
    return false;
}
static void arithmetic(Lowering *l, Known *w, Term *t, Label *no) {
    static const struct {
        const char *name;
        PpnOp op;
    } order[] = {{"<", PPN_LT}, {">", PPN_GT}, {"=<", PPN_LE}, {">=", PPN_GE}, {"=:=", PPN_EQ}};
    unsigned parts = MOST_PARTS;
    PpnOperand a, b;
    if (has(t, "is", 2)) {
        Term *x = raw_arg(t, 0);
        if (!number(l, w, raw_arg(t, 1), &b, &parts)) {
            decline(l);
            return;
        }
        if (pl_tag(raw_arg(t, 1)) == VARIABLE && !b.literal) {
            /* What another variable stands for has to be a number. */
            a = in(fresh(l));
            emit(l, (PpnCode){.kind = PPN_BINARY, .op = PPN_ADD, .dst = a.reg, .a = b, .b = whole(0)});
            b = a;
        }
        if (compound(x))
            jump(l, no);
        else
            match(l, w, b, x, no);
        return;
    }
    if (!number(l, w, raw_arg(t, 0), &a, &parts) || !number(l, w, raw_arg(t, 1), &b, &parts)) {
        decline(l);
        return;
    }
    if (has(t, "=\\=", 2)) {
        differ(l, PPN_EQ, a, b, no);
        return;
    }
    for (size_t i = 0; i < sizeof(order) / sizeof(*order); ++i)
        if (has(t, order[i].name, 2)) {
            test(l, order[i].op, a, b, no);
            return;
        }
    decline(l);
}

/* A test of what a term is, var/1, atom/1 and the like. */
static void type_test(Lowering *l, Known *w, const Code *code, Label *no) {
    const uint16_t accepted = code->supply.accepted;
    const Tag nil = pl_swi(l->p) ? PL_NIL : FUNCTOR;
    Term *t = raw_arg(code->term, 0);
    Tag tag = compound(t) ? PL_NULLARY : pl_is_nil(l->p, t) ? nil : pl_tag(t);
    if (tag == VARIABLE) {
        const Slot *s = variable_slot(w, t);
        PpnOperand x = s->value;
        if (s->lost) {
            decline(l);
            return;
        }
        if (s->known && !x.literal) {
            unsigned kinds = (accepted & 1u << INTEGER ? PPN_KIND_INT : 0) |
                             (accepted & 1u << FUNCTOR ? PPN_KIND_SYMBOL : 0) |
                             (accepted & 1u << PL_NULLARY ? PPN_KIND_EXPRESSION : 0);
            bool names = accepted & 1u << FUNCTOR, empty = accepted & 1u << nil;
            if (empty && !names)
                decline(l);
            test(l, PPN_KIND_IN, x, whole(kinds), no);
            if (names && !empty)
                differ(l, PPN_SAME, x, symbol(EMPTY_LIST), no);
            return;
        }
        if (s->known && x.literal_type == PPN_TYPE_INT)
            tag = INTEGER;
        else if (s->known)
            tag = x.value == symbol(EMPTY_LIST).value ? nil : FUNCTOR;
    }
    if (!(accepted & 1u << tag))
        jump(l, no);
}

/* A predicate whose calls depend on nothing but its clauses. Those of a dynamic one can
 * change, but not while a run goes on. */
static bool fits(const Pred *pred) {
    return pred->defined && !pred->enclosed && !pred->tabled &&
           !pred->wrapping && !pred->matches && !pred->meta_arguments && !(pred->marks & PL_DET) &&
           pred->arity <= PPN_MAX_ARITY && pred->all.count && pred->all.count <= MOST_CLAUSES;
}
/* The first goal of a clause that runs ties its name to the definition that it finds, and
 * a program can see that. So until then the goal is left to the search. */
static Pred *meaning(Pl *p, const Pred *entry, bool argument) {
    Pred *pred = pl_effective_pred((Pred *)entry);
    if (!pl_settles(pred))
        pred = argument || entry->apart ? pl_sought_procedure(p, (Pred *)entry, false) : NULL;
    return pred && fits(pred) ? pred : NULL;
}
/* A replaceable built-in is usable only while normal name lookup
 * would still reach it. Recheck even a cached run on each entry. */
static bool original_test(Pl *p, const Pred *entry) {
    Pred *actual = pl_sought_procedure(p, (Pred *)entry, false);
    return !pl_settles(actual) && !actual->wrapping;
}

static bool uses_test(Lowering *l, const Code *code) {
    if (!original_test(l->p, code->declaration))
        return false;
    for (uint32_t i = 0; i < l->name_count; ++i)
        if (l->names[i].entry == code->declaration && l->names[i].primitive)
            return true;
    if (l->name_count == MOST_NAMES)
        return false;
    l->names[l->name_count++] = (Meaning){.entry = code->declaration, .primitive = true};
    return true;
}

/* These tests depend on their current definitions. A pending variable
 * in a private slot cannot have an attribute. For a character class the
 * ground code selects at most one answer. A non-integer, a non-ASCII
 * code or a class not known here goes to ordinary search, including
 * any error, enumeration or relation between two characters. */
static bool builtin_test(Lowering *l, Known *w, const Code *code, Label *no) {
    if (!pl_names_procedure(code) || !code->declaration->builtin)
        return false;
    Term *t = pl_plain_goal(code);
    const PlSignature *sig = code->declaration->builtin;
    if (sig->kind == PL_ATTRIBUTES && has(t, "attvar", 1)) {
        Term *arg = raw_arg(t, 0);
        if (pl_tag(arg) != VARIABLE)
            return false;
        Slot *s = variable_slot(w, arg);
        if (s->known || s->lost || !uses_test(l, code))
            return false;
        jump(l, no);
        return true;
    }
    if (sig->holds != pl_character_type || !has(t, "code_type", 2) ||
        !is_atom(raw_arg(t, 1)) || pl_tag(raw_arg(t, 0)) != VARIABLE)
        return false;
    Slot *s = variable_slot(w, raw_arg(t, 0));
    if (!s->known || s->lost || (s->value.literal && s->value.literal_type != PPN_TYPE_INT))
        return false;
    PlCodeInterval intervals[12];
    size_t count = pl_ascii_intervals(pl_name(raw_arg(t, 1)), intervals,
                                      sizeof(intervals) / sizeof(*intervals));
    if (count == SIZE_MAX || !uses_test(l, code))
        return false;
    Label accept = {0}, outside = {0};
    test(l, PPN_GE, s->value, whole(0), &outside);
    test(l, PPN_LE, s->value, whole(127), &outside);
    for (size_t i = 0; i < count; ++i) {
        test(l, PPN_GE, s->value, whole(intervals[i].low), no);
        test(l, PPN_GT, s->value, whole(intervals[i].high), &accept);
    }
    jump(l, no);
    place(l, &outside);
    decline(l);
    place(l, &accept);
    return true;
}
static Pred *procedure(Lowering *l, const Code *code) {
    if (!pl_names_procedure(code))
        return NULL;
    bool argument = code->supply.called;
    Pred *pred = meaning(l->p, code->declaration, argument);
    for (uint32_t i = 0; i < l->name_count; ++i)
        if (!l->names[i].primitive && l->names[i].entry == code->declaration &&
            l->names[i].argument == argument)
            return pred;
    if (l->name_count == MOST_NAMES)
        l->failed = true;
    else
        l->names[l->name_count++] = (Meaning){code->declaration, pred, argument, false};
    return pred;
}
static bool same_version(const Version *a, const Version *b) {
    return a->pred == b->pred && a->results == b->results && a->first == b->first &&
           a->told == b->told && a->seen == b->seen;
}
/* How many variables T has, one that comes again counted again, and in OTHERS how many
 * other parts, as far as a short look goes. */
static unsigned variables_of(Term *t, unsigned *others) {
    if (pl_tag(t) == VARIABLE)
        return 1;
    unsigned n = 0;
    ++*others;
    for (unsigned i = 0; i < pl_arity(t) && *others <= SHORT_LOOK; ++i)
        n += variables_of(raw_arg(t, i), others);
    return n;
}
/* The search takes no notice of a later clause if a short look at its head excludes it.
 * Does it see the whole head, but for variables that come again? */
static bool in_view(const Clause *c, bool *again) {
    unsigned others = 0, n = 0;
    for (unsigned i = 0; i < c->owner->arity; ++i)
        n += variables_of(raw_arg(c->head, i), &others);
    *again = n > c->head_slots;
    return others <= SHORT_LOOK;
}
static bool all_in_view(const Pl *p, const Pred *pred) {
    bool again;
    for (const Link *link = pred->all.first; link; link = link->next)
        if (pl_present(p, link->clause) && !in_view(link->clause, &again))
            return false;
    return true;
}
static uint32_t version(Lowering *l, Version v) {
    uint32_t i = 0;
    while (i < l->count && !same_version(&l->versions[i], &v))
        ++i;
    if (i < l->count)
        return i;
    if (l->count == MOST_VERSIONS) {
        l->failed = true;
        return 0;
    }
    l->versions[l->count] = v;
    return l->count++;
}
/* The results of the clause that is compiled now are those of the call, in order. */
static bool hands_on(Lowering *l, Known *w, Slot *const *outputs, uint32_t count) {
    uint32_t k = 0;
    for (uint32_t i = 0; i < l->now->pred->arity; ++i) {
        if (!(l->now->results & pl_column(i)))
            continue;
        Term *t = raw_arg(l->clause->head, i);
        if (k == count || pl_tag(t) != VARIABLE || variable_slot(w, t) != outputs[k])
            return false;
        ++k;
    }
    return k == count;
}
/* The open field occurs exactly once. All its siblings must already
 * be values, so no other result can inspect or share this position. */
static bool result_field(Lowering *l, Known *w, Slot *output, Term *result,
                         uint32_t position, PpnCode *extend) {
    if (!compound(result) || assignable(l, result) || pl_arity(result) >= MOST_PARTS)
        return false;
    uint32_t n = pl_arity(result), field = 0;
    for (uint32_t k = 0; k < n; ++k) {
        Term *part = raw_arg(result, k);
        if (pl_tag(part) == VARIABLE && variable_slot(w, part) == output) {
            if (field)
                return false;
            field = k + 1;
        }
    }
    PpnView *v = &l->view;
    if (!field || v->arg_len + n + 1 > MOST_CODE)
        return false;
    uint32_t base = (uint32_t)v->arg_len;
    v->arg_len += n + 1;
    v->args[base] = symbol(constructor(l, result));
    v->args[base + field] = whole(0); /* unobservable until filled */
    unsigned parts = MOST_PARTS;
    for (uint32_t k = 1; k <= n; ++k)
        if (k != field && !value_of(l, w, raw_arg(result, k - 1), &v->args[base + k], &parts))
            return false;
    *extend = (PpnCode){.kind = PPN_EXTEND, .dst = field, .position = (uint8_t)position,
                        .first_arg = base, .argc = n + 1};
    return true;
}

/* Callee outputs are distinct and in the order of the caller's results.
 * Each either passes straight through or fills its own constructor. Build
 * all known siblings before extending any of the private prefixes. */
static bool extend_results(Lowering *l, Known *w, Slot *const *outputs, uint32_t count,
                           Term *const *shapes) {
    PpnView *v = &l->view;
    size_t code = v->code_len, args = v->arg_len;
    uint32_t registers = l->registers;
    PpnCode pending[PPN_MAX_ARITY];
    uint32_t made = 0, k = 0;
    for (uint32_t i = 0; i < l->now->pred->arity; ++i) {
        if (!(l->now->results & pl_column(i)))
            continue;
        Term *t = shapes && shapes[i] ? shapes[i] : raw_arg(l->clause->head, i);
        if (k == count)
            goto decline;
        if (pl_tag(t) != VARIABLE || variable_slot(w, t) != outputs[k]) {
            if (!result_field(l, w, outputs[k], t, k, &pending[made]))
                goto decline;
            ++made;
        }
        ++k;
    }
    if (k != count || !made)
        goto decline;
    for (uint32_t i = 0; i < made; ++i)
        emit(l, pending[i]);
    l->extends = true;
    return true;
decline:
    v->arg_len = args;
    v->code_len = code;
    l->registers = registers;
    return false;
}
static void call(Lowering *l, Known *w, const Code *code, Label *no, Place at, Term *const *shapes) {
    Pred *pred = procedure(l, code);
    if (!pred || (at.seen && !all_in_view(l->p, pred))) {
        decline(l);
        return;
    }
    Term *t = pl_plain_goal(code);
    Version v = {.pred = pred, .first = at.first, .told = no != &l->none || l->now->told,
                 .seen = at.seen};
    PpnOperand args[PPN_MAX_ARITY];
    Slot *outputs[PPN_MAX_ARITY];
    uint32_t given = 0, count = 0;
    for (uint32_t i = 0; i < pred->arity; ++i) {
        Term *a = raw_arg(t, i);
        Slot *s = pl_tag(a) == VARIABLE ? variable_slot(w, a) : NULL;
        bool open = s && !s->known && !s->lost;
        for (uint32_t k = 0; open && k < count; ++k)
            open = outputs[k] != s;
        if (open) {
            v.results |= pl_column(i);
            outputs[count++] = s;
        } else if (!closed_value(l, w, a, &args[given++])) {
            decline(l);
            return;
        }
    }
    uint32_t callee = version(l, v);
    /* A recursive call must share its version, especially when it
     * extends the result of a tail call. Its mark cannot establish
     * which clause the outer call reached. */
    if (!callee)
        l->last_mark = false;
    PpnView *view = &l->view;
    if (l->failed || view->arg_len + given > MOST_CODE) {
        l->failed = true;
        return;
    }
    memcpy(view->args + view->arg_len, args, given * sizeof(*args));
    PpnCode ins = {.kind = PPN_CALL, .callee = callee, .first_arg = (uint32_t)view->arg_len,
                   .argc = given};
    view->arg_len += given;
    if (at.tail && v.first == l->now->first && v.told == l->now->told &&
        v.seen == l->now->seen &&
        ((!shapes && hands_on(l, w, outputs, count)) ||
         (!callee && l->now == l->versions && count && !l->undecided &&
          extend_results(l, w, outputs, count, shapes)))) {
        ins.kind = PPN_TAIL_CALL;
        emit(l, ins);
        return;
    }
    if (shapes) {
        decline(l);
        return;
    }
    l->returns |= at.last;
    ins.dst = fresh(l);
    emit(l, ins);
    PpnOperand result = in(ins.dst);
    if (count > 1) {
        PpnCode parts = {.kind = PPN_MATCH, .a = result, .first_op = (uint32_t)view->match_op_len,
                         .op_count = count + 1};
        if (view->match_op_len + count + 1 > MOST_CODE) {
            l->failed = true;
            return;
        }
        view->match_ops[view->match_op_len++] =
            (PpnMatchOp){.kind = PPN_MATCH_EXPR, .source = 0, .operand = 1, .length = count};
        for (uint32_t k = 0; k < count; ++k) {
            uint32_t reg = fresh(l);
            view->match_ops[view->match_op_len++] =
                (PpnMatchOp){.kind = PPN_MATCH_BIND, .source = k + 1, .operand = reg};
            define(outputs[k], in(reg));
        }
        emit_to(l, parts, no);
        return;
    }
    if (v.told && !count)
        emit_to(l, (PpnCode){.kind = PPN_BRANCH, .a = result}, no);
    else if (v.told)
        differ(l, PPN_SAME, result, symbol(NO_ANSWER), no);
    if (count)
        define(outputs[0], result);
}

/* The clause has come to its end. */
static void answer(Lowering *l, Known *w) {
    if (l->dead)
        return;
    PpnOperand results[PPN_MAX_ARITY], all = truth(true);
    uint32_t count = 0;
    for (uint32_t i = 0; i < l->now->pred->arity; ++i)
        if (l->now->results & pl_column(i) &&
            !closed_value(l, w, raw_arg(l->clause->head, i), &results[count++])) {
            decline(l);
            return;
        }
    PpnView *v = &l->view;
    if (count == 1)
        all = results[0];
    else if (count) {
        if (v->arg_len + count > MOST_CODE) {
            l->failed = true;
            return;
        }
        memcpy(v->args + v->arg_len, results, count * sizeof(*results));
        all = in(fresh(l));
        emit(l, (PpnCode){.kind = PPN_BUILD, .dst = all.reg, .first_arg = (uint32_t)v->arg_len,
                          .argc = count});
        v->arg_len += count;
    }
    emit(l, (PpnCode){.kind = PPN_RETURN, .a = all});
}

static void goals(Lowering *, Known *, Code *, Label *no, Place);
/* Two ways that each gave variables a value meet. JOINED has the register of each
 * variable that the first of them gave one. */
static uint32_t *leave(Lowering *l, const Known *before, Known *way) {
    uint32_t *joined = pl_alloc(&l->p->scratch, ((size_t)way->count + 1) * sizeof(*joined));
    for (uint32_t i = 0; i < way->count; ++i) {
        const Slot *s = slot(way, i);
        if (!s->known || slot((Known *)before, i)->known)
            continue;
        joined[i] = fresh(l) + 1;
        emit(l, (PpnCode){.kind = PPN_MOVE, .dst = joined[i] - 1, .a = s->value});
    }
    return joined;
}
static void meet_ways(Lowering *l, Known *w, Known *one, const uint32_t *joined, Known *other) {
    Known both = another_way(l, w);
    for (uint32_t i = 0; i < w->count; ++i) {
        if (slot(w, i)->known)
            continue;
        const Slot *a = slot(one, i), *b = slot(other, i);
        Slot s = {.same = i};
        if (a->known && b->known) {
            emit(l, (PpnCode){.kind = PPN_MOVE, .dst = joined[i] - 1, .a = b->value});
            define(&s, in(joined[i] - 1));
        } else if (a->known || b->known || a->lost || b->lost ||
                   one->slots[i].same != other->slots[i].same)
            s.lost = true;
        else
            s = one->slots[i];
        both.slots[i] = s;
    }
    *w = both;
}
static void either(Lowering *l, Known *w, Code *condition, Code *then, Code *otherwise, Label *no,
                   Place at) {
    Label fails = {0}, end = {0};
    Known one = another_way(l, w), other = another_way(l, w);
    at.branch = true;
    goals(l, &one, condition, &fails, (Place){.first = true, .inner = true});
    goals(l, &one, then, no, at);
    bool first = !l->dead;
    uint32_t *joined = first ? leave(l, w, &one) : NULL;
    jump(l, &end);
    place(l, &fails);
    if (otherwise)
        goals(l, &other, otherwise, no, at);
    else
        jump(l, no);
    if (first && !l->dead)
        meet_ways(l, w, &one, joined, &other);
    else
        *w = first ? one : other;
    place(l, &end);
}
static bool commits(const Code *code) {
    for (; code->op == BOTH; code = code->right)
        if (code->left->op == CUT)
            return true;
    return code->op == CUT;
}
static void goal(Lowering *l, Known *w, Code *code, Label *no, Place at) {
    Term *t = code->term;
    unsigned parts = MOST_PARTS;
    switch (code->op) {
    case SUCCEED: return;
    case FAIL: jump(l, no); return;
    case BOTH: goals(l, w, code, no, at); return;
    case CUT:
        /* What came before was asked for one answer only. The alternatives that it
         * has left are gone now, but only on this way. */
        if ((l->undecided && !at.inner) || (at.seen && at.branch))
            decline(l);
        return;
    case EITHER:
        if (code->left->op == IF)
            either(l, w, code->left->left, code->left->right, code->right, no, at);
        else
            decline(l);
        return;
    case IF: either(l, w, code->left, code->right, NULL, no, at); return;
    case NEGATE: {
        if (!code->left)
            break;
        Label fails = {0};
        Known way = another_way(l, w);
        goals(l, &way, code->left, &fails, (Place){.first = true, .inner = true});
        jump(l, no);
        place(l, &fails);
        return;
    }
    case META:
        if (!code->left)
            break;
        goals(l, w, code->left, no, (Place){.first = at.first, .inner = true, .seen = at.seen});
        return;
    case ARITHMETIC: arithmetic(l, w, t, no); return;
    case UNIFY:
    case CHECK_UNIFY: unite(l, w, raw_arg(t, 0), raw_arg(t, 1), no, &parts); return;
    case REFUTE_UNIFY: {
        Label fails = {0};
        Known way = another_way(l, w);
        unite(l, &way, raw_arg(t, 0), raw_arg(t, 1), &fails, &parts);
        jump(l, no);
        place(l, &fails);
        return;
    }
    case IDENTICAL:
    case DISTINCT: {
        PpnOperand a, b;
        if (!closed_value(l, w, raw_arg(t, 0), &a) || !closed_value(l, w, raw_arg(t, 1), &b))
            break;
        if (code->op == IDENTICAL)
            equal(l, a, b, no);
        else
            differ(l, PPN_SAME, a, b, no);
        return;
    }
    case CALL:
        if (code->supply.kind == PL_SUPPLY_TEST)
            type_test(l, w, code, no);
        else if (code->supply.kind == PL_SUPPLY_STANDARD && has(t, "ground", 1) &&
                 pl_tag(raw_arg(t, 0)) == VARIABLE) {
            Slot *s = variable_slot(w, raw_arg(t, 0));
            if (s->lost)
                decline(l);
            else if (!s->known)
                jump(l, no);
            else
                l->ground_inputs = true;
        } else if (!builtin_test(l, w, code, no))
            call(l, w, code, no, at, NULL);
        return;
    default: break;
    }
    decline(l);
}
/* In a body equation immediately before the final call the head's
 * output can have the same shape as if written in the head itself.
 * The output cannot be used again as an input or as the open field. */
static Term *output_shape(Known *w, Slot *out, const Code *equation) {
    if (equation->op != UNIFY || out->lost || out->known)
        return NULL;
    for (unsigned i = 0; i < 2; ++i) {
        Term *a = raw_arg(equation->term, i), *b = raw_arg(equation->term, 1 - i);
        if (pl_tag(a) == VARIABLE && variable_slot(w, a) == out && compound(b)) {
            for (unsigned j = 0; j < pl_arity(b); ++j) {
                Term *field = raw_arg(b, j);
                if (pl_tag(field) == VARIABLE && !variable_slot(w, field)->known)
                    return b;
            }
        }
    }
    return NULL;
}

/* Inspect the final group of equations, or lower it if SHAPES is
 * supplied. Only a fresh result can be deferred. Ordinary equations,
 * including aliases of two fresh variables, keep their original order. */
static bool result_equations(Lowering *l, Known *w, Code *code, Term **shapes,
                             bool *found, Label *no) {
    while (code->op == BOTH) {
        if (!result_equations(l, w, code->left, shapes, found, no))
            return false;
        code = code->right;
    }
    if (code->op != UNIFY)
        return false;
    for (uint32_t i = 0; i < l->now->pred->arity; ++i) {
        if (!(l->now->results & pl_column(i)))
            continue;
        Term *dest = raw_arg(l->clause->head, i);
        if (pl_tag(dest) != VARIABLE)
            continue;
        Slot *out = variable_slot(w, dest);
        Term *shape = output_shape(w, out, code);
        if (shape) {
            *found = true;
            if (shapes) {
                shapes[i] = shape;
                out->lost = true;
            }
            return true;
        }
    }
    if (shapes)
        goal(l, w, code, no, (Place){0});
    return true;
}

static bool result_tail(Lowering *l, Known *w, Code *first, Code *rest, Label *no, Place at) {
    bool found = false;
    if (first->op == EITHER && first->left->op == IF && rest->op == CALL &&
        pl_names_procedure(rest) &&
        result_equations(l, w, first->left->right, NULL, &found, no) &&
        result_equations(l, w, first->right, NULL, &found, no) && found) {
        /* The two branches can extend different positions. Only the
         * final call is duplicated, never the condition. */
        Code yes = {.op = BOTH, .left = first->left->right, .right = rest};
        Code other = {.op = BOTH, .left = first->right, .right = rest};
        either(l, w, first->left->left, &yes, &other, no, at);
        return true;
    }
    if (!result_equations(l, w, first, NULL, &found, no) || !found)
        return false;
    Code *tail = rest;
    while (tail->op == BOTH && tail->left->op == UNIFY)
        tail = tail->right;
    if (tail->op != CALL || !pl_names_procedure(tail))
        return false;
    Term *shapes[PPN_MAX_ARITY] = {0};
    result_equations(l, w, first, shapes, &found, no);
    for (; rest != tail && !l->dead && !l->failed; rest = rest->right)
        result_equations(l, w, rest->left, shapes, &found, no);
    if (!l->dead && !l->failed)
        call(l, w, tail, no, at, shapes);
    return true;
}

/* A conjunction. Its last goal has the PLACE of the whole. */
static void goals(Lowering *l, Known *w, Code *code, Label *no, Place at) {
    while (!l->dead && !l->failed) {
        Code *rest = code->op == BOTH ? code->right : NULL;
        if (!rest) {
            goal(l, w, code, no, at);
            if (at.last)
                answer(l, w);
            return;
        }
        if (at.tail && !l->undecided && l->now == l->versions && l->now->results &&
            result_tail(l, w, code->left, rest, no, at))
            return;
        const Code *next = rest->op == BOTH ? rest->left : rest;
        goal(l, w, code->left, no,
             (Place){.first = next->op == CUT, .inner = at.inner, .branch = at.branch,
                     .seen = at.seen && !commits(rest)});
        code = rest;
    }
}

/* The inputs against the head of C. */
static void head(Lowering *l, Known *w, const Clause *c, Label *no) {
    uint32_t k = 0;
    for (uint32_t i = 0; i < c->owner->arity && !l->dead; ++i)
        if (!(l->now->results & pl_column(i)))
            match(l, w, in(k++), raw_arg(c->head, i), no);
}
/* No call fits the heads of both. */
static bool apart(const Lowering *l, const Clause *a, const Clause *b) {
    for (uint32_t i = 0; i < a->owner->arity; ++i) {
        const Term *x = raw_arg(a->head, i), *y = raw_arg(b->head, i);
        if (l->now->results & pl_column(i) || pl_tag(x) == VARIABLE || pl_tag(y) == VARIABLE)
            continue;
        if (pl_tag(x) != pl_tag(y) || pl_arity(x) != pl_arity(y) ||
            (pl_tag(x) == FUNCTOR && strcmp(pl_name(x), pl_name(y))) ||
            (pl_tag(x) == INTEGER && pl_i64(x) != pl_i64(y)))
            return true;
    }
    return false;
}
static const Link *later(const Lowering *l, const Clause *c, const Link *link) {
    while (link && (!pl_present(l->p, link->clause) || apart(l, c, link->clause)))
        link = link->next;
    return link;
}
/* Whether a body has no more than *LEFT goals, and none that lies DEPTH deep. */
static bool modest(const Code *code, unsigned depth, unsigned *left) {
    while (code) {
        if (!depth || !*left)
            return false;
        --*left;
        if (pl_branch(code->op)) {
            if (!modest(code->left, depth - 1, left))
                return false;
            code = code->right;
        } else if (code->op == NEGATE || code->op == META) {
            code = code->left;
            --depth;
        } else
            break;
    }
    return true;
}
/* A goal without calls or cuts, which a clause can begin with before it is chosen. */
static bool plain(const Code *code) {
    unsigned left = MOST_PARTS;
    while (code && code->op != CUT && left--) {
        if (code->op != BOTH)
            return code->op == ARITHMETIC || code->op == SUCCEED || code->op == FAIL ||
                   (code->op == CALL && code->supply.kind == PL_SUPPLY_TEST) ||
                   (pl_binary_term_op(code->op) && code->op != COPY_TERM);
        if (!plain(code->left))
            return false;
        code = code->right;
    }
    return false;
}
static void no_clause_fits(Lowering *, Known *, const Code *, Label *no, unsigned depth);
/* The run goes on at NO if the goals from CODE on begin with tests that fail, or after
 * these with a call that fits no clause. Else nothing is said. */
static void first_goals(Lowering *l, Known *w, Code *code, Label *no, unsigned depth) {
    while (code && !l->dead) {
        Code *first = code->op == BOTH ? code->left : code;
        if (plain(first))
            goal(l, w, first, no, (Place){0});
        else {
            if (depth && first->op == CALL)
                no_clause_fits(l, w, first, no, depth - 1);
            return;
        }
        code = code->op == BOTH ? code->right : NULL;
    }
}
/* How often S comes in T, or 2 if T is too large for a look. */
static unsigned occurrences(Known *w, const Slot *s, const Term *t, unsigned *parts) {
    if (!*parts)
        return 2;
    --*parts;
    if (pl_tag(t) == VARIABLE)
        return variable_slot(w, t) == s;
    unsigned n = 0;
    for (unsigned i = 0; i < pl_arity(t) && n < 2; ++i)
        n += occurrences(w, s, raw_arg(t, i), parts);
    return n;
}
/* The variables of T can be anything. False if T is too large for a look. */
static bool lose(Known *w, const Term *t, unsigned *parts) {
    if (!*parts)
        return false;
    --*parts;
    if (pl_tag(t) == VARIABLE) {
        Slot *s = variable_slot(w, t);
        s->lost |= !s->known;
    }
    for (unsigned i = 0; i < pl_arity(t); ++i)
        if (!lose(w, raw_arg(t, i), parts))
            return false;
    return true;
}
/* The search comes to the later clause only when it has come back. Until then the program
 * can have given a dynamic predicate the clause that fits. An argument that has no value
 * is an unbound variable for the clauses only if it is one that comes nowhere else in the
 * call. Of another one a test can hold that fails for a variable. */
static void no_clause_fits(Lowering *l, Known *w, const Code *code, Label *no, unsigned depth) {
    Pred *pred = procedure(l, code);
    if (!pred || pred->dynamic || l->view.code_len > MOST_CODE / 2)
        return;
    PpnOperand values[PPN_MAX_ARITY];
    uint32_t known = 0, unbound = 0;
    const Term *t = pl_plain_goal(code);
    for (uint32_t i = 0; i < pred->arity; ++i) {
        Term *a = raw_arg(t, i);
        unsigned parts = MOST_PARTS;
        if (closed_value(l, w, a, &values[i]))
            known |= pl_column(i);
        else if (pl_tag(a) == VARIABLE && !variable_slot(w, a)->lost &&
                 occurrences(w, variable_slot(w, a), t, &parts) == 1)
            unbound |= pl_column(i);
    }
    Label fits = {0};
    for (const Link *link = pred->all.first; link && !l->dead; link = link->next) {
        const Clause *c = link->clause;
        unsigned left = MOST_GOALS, parts = MOST_PARTS;
        if (!pl_present(l->p, c))
            continue;
        Known own = variables(l, c);
        Label next = {0};
        for (uint32_t i = 0; i < pred->arity && !l->dead; ++i)
            if (known & pl_column(i))
                match(l, &own, values[i], raw_arg(c->head, i), &next);
        bool clear = true;
        for (uint32_t i = 0; i < pred->arity && clear; ++i)
            clear = (known | unbound) & pl_column(i) || lose(&own, raw_arg(c->head, i), &parts);
        if (clear && modest(c->code, MOST_NESTED, &left))
            first_goals(l, &own, c->code, &next, depth);
        jump(l, &fits);
        place(l, &next);
    }
    jump(l, no);
    place(l, &fits);
}
/* None of the clauses after C fits the call too. The search keeps those as alternatives
 * that fail only in a goal, since its look goes no further than the heads and a type test
 * that comes first. */
static void refute(Lowering *l, const Clause *c, const Link *link) {
    l->refutes = true;
    bool seen = l->now->seen, again;
    while (!l->dead && !l->failed && (link = later(l, c, link))) {
        const Clause *rival = link->clause;
        Label no = {0}, fails = {0};
        Known w = variables(l, rival);
        head(l, &w, rival, &no);
        enum { CALLS = 2 }; /* one within another */
        Code *code = rival->code;
        if (rival->tested_argument && !l->dead &&
            !(l->now->results & pl_column(rival->tested_argument - 1u))) {
            Code *first = code->op == BOTH ? code->left : code;
            if (seen && first->op == BOTH)
                decline(l);
            goal(l, &w, first, &no, (Place){0});
            code = code->op == BOTH ? code->right : NULL;
        }
        first_goals(l, &w, code, &fails, CALLS);
        decline(l);
        if (seen && in_view(rival, &again) && again) {
            place(l, &no);
            decline(l);
        }
        place(l, &fails);
        if (seen)
            emit(l, (PpnCode){.kind = PPN_MARK, .position = VISIBLE_CHOICE});
        place(l, &no);
        link = link->next;
    }
}
static void clause(Lowering *l, const Link *link, Label *next) {
    const Clause *c = l->clause = link->clause;
    const Link *rivals = later(l, c, link->next);
    Known w = variables(l, c);
    head(l, &w, c, next);
    Code *code = c->code;
    Label *no = rivals ? next : &l->none;
    Place end = {.first = l->now->first, .last = true, .tail = true, .seen = l->now->seen};
    l->undecided = rivals != NULL;
    if (commits(code)) {
        /* Up to the cut it is a condition. */
        while (!l->dead && l->undecided) {
            Code *first = code->op == BOTH ? code->left : code;
            code = code->op == BOTH ? code->right : NULL;
            if (first->op == CUT)
                break;
            const Code *after = code->op == BOTH ? code->left : code;
            goal(l, &w, first, no, (Place){.first = after->op == CUT});
        }
        no = &l->none;
        l->undecided = false;
    } else if (l->undecided && !l->now->first) {
        while (code && !l->dead) {
            Code *first = code->op == BOTH ? code->left : code;
            if (!plain(first))
                break;
            goal(l, &w, first, no, (Place){0});
            code = code->op == BOTH ? code->right : NULL;
        }
        refute(l, c, rivals);
        no = &l->none;
        l->undecided = false;
    } else
        end.tail = !rivals;
    if (code)
        goals(l, &w, code, no, end);
    else
        answer(l, &w);
}

/* What a version returns when it has no answer. Its other results are of any type. */
static PpnOperand no_answer(const Version *v) {
    return v->results ? symbol(NO_ANSWER) : truth(false);
}
static void lower_version(Lowering *l, uint32_t i) {
    PpnView *v = &l->view;
    const Version *now = l->now = &l->versions[i];
    uint32_t inputs = 0;
    PpnEquation e = {.first_op = (uint32_t)v->match_op_len, .first_code = (uint32_t)v->code_len};
    for (uint32_t k = 0; k < now->pred->arity; ++k)
        inputs += !(now->results & pl_column(k));
    if (v->match_op_len + inputs > MOST_CODE) {
        l->failed = true;
        return;
    }
    for (uint32_t k = 0; k < inputs; ++k)
        v->match_ops[v->match_op_len++] =
            (PpnMatchOp){.kind = PPN_MATCH_BIND, .source = k, .operand = k};
    l->registers = inputs;
    l->none = (Label){0};
    l->dead = false;
    Label next = {0};
    for (const Link *link = now->pred->all.first; link; link = link->next) {
        unsigned left = MOST_GOALS;
        if (pl_present(l->p, link->clause) && !modest(link->clause->code, MOST_NESTED, &left))
            decline(l);
    }
    for (const Link *link = now->pred->all.first; link; link = link->next) {
        if (!pl_present(l->p, link->clause))
            continue;
        place(l, &next);
        if (l->dead)
            break;
        if (!i && l->last_mark && link == now->pred->all.last)
            emit(l, (PpnCode){.kind = PPN_MARK, .position = FINAL_CLAUSE});
        clause(l, link, &next);
    }
    place(l, &next);
    place(l, &l->none);
    emit(l, now->told ? (PpnCode){.kind = PPN_RETURN, .a = no_answer(now)}
                      : (PpnCode){.kind = PPN_FAIL});
    e.arity = e.op_count = inputs;
    e.registers = l->registers;
    e.end_code = (uint32_t)v->code_len;
    v->equations[i] = e;
    v->heads[i] = (PpnHead){.arity = inputs, .first_equation = i, .equation_count = 1};
}
static bool returns(const PpnView *v, const PpnEquation *e) {
    for (uint32_t c = e->first_code; c < e->end_code; ++c)
        if (v->code[c].kind == PPN_RETURN)
            return true;
    return false;
}

/* The ordinary cursor already tests constructors. An inspected field
 * adds a decision only when it has to equal a literal or another field. */
static bool tests_field(const PpnView *v, const PpnCode *c) {
    for (uint32_t j = 0; j < c->op_count; ++j) {
        const PpnMatchOp *op = &v->match_ops[c->first_op + j];
        if (op->kind == PPN_MATCH_SAME ||
            (op->kind == PPN_MATCH_ATOM && (!j || op[-1].kind != PPN_MATCH_EXPR)))
            return true;
    }
    return false;
}

/* A pure prefix can prove failure even when ordinary search must
 * deliver every answer. Require a local rejection before building,
 * computing or calling anything, or an actual choice of a remaining
 * clause. A wrapper that calls a whole computation before declining
 * would make the search repeat it. */
static bool tests_only(const Lowering *l, const PpnEquation *e) {
    const PpnView *v = &l->view;
    bool local = true, tested = false, useful = false;
    for (uint32_t i = e->first_code; i < e->end_code; ++i) {
        const PpnCode *c = &v->code[i];
        switch (c->kind) {
        case PPN_TAIL_CALL:
        case PPN_RETURN: return false;
        case PPN_BINARY:
        case PPN_BUILD:
        case PPN_CALL: local = false; break;
        case PPN_MARK: useful |= c->position == FINAL_CLAUSE && l->last_mark && tested; break;
        case PPN_MATCH:
        case PPN_BRANCH_BINARY:
        case PPN_BRANCH:
            tested = true;
            if (local && c->target < e->end_code && v->code[c->target].kind == PPN_FAIL &&
                (c->kind != PPN_MATCH || tests_field(v, c)))
                useful = true;
            break;
        default: break;
        }
    }
    return useful;
}
/* A useful entry either returns, can reject the call after a test,
 * or tail-calls another version with a known result type. */
static bool known_exit(const Lowering *l) {
    const PpnView *v = &l->view;
    bool can[MOST_VERSIONS];
    for (uint32_t i = 0; i < l->count; ++i)
        can[i] = v->equations[i].result_type != PPN_TYPE_UNKNOWN;
    for (bool more = true; more;) {
        more = false;
        for (uint32_t i = 0; i < l->count; ++i)
            for (uint32_t c = v->equations[i].first_code; !can[i] && c < v->equations[i].end_code; ++c)
                if (v->code[c].kind == PPN_RETURN ||
                    (v->code[c].kind == PPN_TAIL_CALL && can[v->code[c].callee]))
                    more = can[i] = true;
    }
    return can[0];
}
static void lower(Lowering *l) {
    PpnView *v = &l->view;
    for (uint32_t i = 0; i < l->count && !l->failed; ++i) {
        lower_version(l, i);
        PpnEquation *e = &v->equations[i];
        if (!l->failed && !returns(v, e) && (i || tests_only(l, e)))
            e->result_type = no_answer(&l->versions[i]).literal_type;
    }
    v->equation_len = v->head_len = l->count;
}

/* What things cost, in instructions, roughly: a step of the search, a turn of a run, a
 * term that it looks at, to begin a run, and to compile a call. */
enum { STEP = 700, TURN = 100, LOAN = 100, RUN = 1000, COMPILATION = 1300000 };
/* A SHARE of all the work so far can go into compiling and into runs that are lost, and so
 * much in ADVANCE. So all of it together stays within a constant factor and a constant of
 * what the search would do alone, whatever the calls are. */
enum { SHARE = 16, ADVANCE = 20 * COMPILATION };
/* In this mode, meant for tests, every call that can be compiled is, whatever it costs. */
static bool eager(void) {
    return ppn_auto_mode() == PPN_AUTO_EAGER;
}
/* Every activation starts counting steps at zero. Retain only the part
 * of the earlier cost those steps have not already paid. This preserves
 * admission at every allowance, including when a long load consists
 * of many short expansion queries (CompilationBudget.unique_carry). */
int64_t pl_unpaid_function_cost(const Pl *p) {
    const uint64_t rate = STEP / SHARE;
    if (p->run.steps > INT64_MAX / rate)
        return 0;
    int64_t earned = (int64_t)(rate * p->run.steps);
    return p->run.lent > earned ? p->run.lent - earned : 0;
}

static bool can_afford(const Pl *p) {
    return p->run.lent <= ADVANCE || pl_unpaid_function_cost(p) <= ADVANCE || eager();
}

/* Saturation lets a pending result check the threshold and then enter
 * the ordinary compiler without charging the same call twice. */
static bool warm(Pl *p, Pred *pred) {
    uint32_t threshold = (uint32_t)WARM_CALLS << pred->changes;
    if (pred->warmth < threshold)
        ++pred->warmth;
    return (pred->warmth >= threshold || eager()) && can_afford(p);
}
bool pl_result_call_due(Pl *p, Pred *pred) {
    return pred->warmth && !pred->functions && !p->run.counted && p->budget < 0 &&
           ppn_auto_mode() != PPN_AUTO_OFF && warm(p, pred);
}

/* A compiled call. Without an IMAGE it is none. Either holds as long as the names of its
 * goals mean the same predicates, and these have the same clauses. */
typedef struct {
    Meaning name;
    uint64_t revision;
} Read;
struct PlFunction {
    struct PlFunction *next, *later; /* of the predicate, and of all */
    PpnImage *image;
    uint32_t results, inputs;
    uint32_t wide; /* these inputs are not always integers */
    bool seen, copies, returns, extends, dynamic, scoped, ground_inputs, refutes, last_mark, diagnose;
    uint64_t base, owner;
    int64_t saved; /* so many turns has it made in runs that worked out, less those of others */
    uint64_t definitions;
    size_t assigned; /* so many constructors could be assigned then */
    size_t count;
    Read reads[];
};

static void forget(Pl *p, struct PlFunction *f) {
    struct PlFunction **at = &p->compiled_calls;
    while (*at != f)
        at = &(*at)->later;
    *at = f->later;
    ppn_free(f->image);
    free(f);
}
void pl_free_functions(Pl *p) {
    while (p->compiled_calls)
        forget(p, p->compiled_calls);
}
/* The same predicate revision can be read under different snapshots
 * or by different owners. Record this extra evidence only for calls
 * whose definitions actually depend on that part of the context. */
static uint64_t read_base(const Pl *p) {
    return p->journal.depth ? p->journal.base : UINT64_MAX;
}
static bool current(Pl *p, struct PlFunction *f) {
    if (f->dynamic && (f->base != read_base(p) ||
                       ((f->scoped || p->journal.depth) && f->owner != p->owned.scope)))
        return false;
    if (f->assigned != pl_assigned_by_now(p))
        return false;
    bool renamed = f->definitions != p->definitions;
    for (size_t i = 0; i < f->count; ++i) {
        const Read *r = &f->reads[i];
        if (r->name.primitive) {
            if (!original_test(p, r->name.entry))
                return false;
            continue;
        }
        const Pred *pred = r->name.meant;
        if ((pred && (r->revision != pred->revision || !fits(pred))) ||
            (renamed && r->name.entry && meaning(p, r->name.entry, r->name.argument) != pred))
            return false;
    }
    f->definitions = p->definitions;
    return true;
}
/* The compound parts of the inputs are not copied but lent to a run. When it first looks
 * at one it asks for it. So a call costs what it looks at, however large its inputs are,
 * and a part that comes out again is the same term. */
enum { WALKS = 4 };
/* A walk down the last parts of a structure, as in a list: where what is open ends, and
 * how many parts were opened AHEAD of it the last time. */
typedef struct {
    const Atom *end;
    uint64_t ahead;
} Walk;
typedef struct {
    Pl *p;
    const PpnImage *image;
    size_t count;
    Walk walks[WALKS];
    uint64_t ahead; /* of all walks together */
    unsigned next;
    bool ground_inputs;
} Loans;
/* The number of a loan is where its term is, so whoever drops the one drops the other. */
static Atom *lent(const PpnHeap *heap, uint64_t word) {
    return (Atom *)(uintptr_t)(ppn_heap_lent(heap, word) << 1);
}
static bool word_of(Loans *l, PpnHeap *heap, Atom *a, uint64_t *word) {
    if (a->kind == ATOM_VAR)
        a = (Atom *)pl_scan_resolve(l->p, a);
    if (cetta_term_is_nil(a, l->p->lists))
        *word = ppn_word_from_symbol(EMPTY_LIST);
    else if (a->kind == ATOM_SYMBOL)
        *word = ppn_word_from_symbol(atom_symbol_register_id(a));
    else if (!atom_is_plain_integer(a) || !ppn_word_from_int(a->ground.ival, word)) {
        ++l->count;
        return ppn_heap_loan(heap, (uint64_t)(uintptr_t)a >> 1, word);
    }
    return true;
}
/* A run over closed inputs may inspect a field whose location was
 * reserved for a possible future assignment. The immutable loan still
 * identifies the original term when a result passes it through. */
static bool can_open(Loans *l, const Atom *a) {
    Pl *p = l->p;
    return a->kind == ATOM_EXPR && a->expr.len > 1 && !atom_is_rational_value(a) &&
           a->expr.elems[0]->kind == ATOM_SYMBOL &&
           !pl_assigned_before(p, pl_assigned_by_now(p),
                               pl_symbol_spelling(p, atom_symbol_register_id(a->expr.elems[0])),
                               a->expr.len - 1, !l->ground_inputs && atom_has_vars(a));
}
/* The term A as an expression, and MORE of the terms that are the last part of one before. */
static bool open_term(Loans *l, PpnHeap *heap, const Atom *a, Walk *walk, uint64_t more,
                      uint64_t *out) {
    Pl *p = l->p;
    uint64_t outer = 0;
    for (*walk = (Walk){.end = a}; can_open(l, a); --more, ++walk->ahead, ++l->ahead) {
        ArenaMark before = arena_mark(&p->scratch);
        uint64_t few[16], word, last;
        uint32_t length = a->expr.len;
        uint64_t *words = length <= 16 ? few : pl_raw(&p->scratch, length * sizeof(*words));
        bool ok = true;
        words[0] = ppn_word_from_symbol(atom_symbol_register_id(a->expr.elems[0])); /* a name, even that of [] */
        for (uint32_t i = 1; ok && i < length; ++i)
            ok = word_of(l, heap, a->expr.elems[i], &words[i]);
        ok = ok && ppn_heap_expression(heap, length, words, &word);
        last = ok ? words[length - 1] : 0;
        arena_reset(&p->scratch, before);
        if (!ok)
            return false;
        if (outer)
            ppn_heap_open(heap, outer, word);
        else
            *out = word;
        outer = last;
        a = walk->end = ppn_word_is_loan(last) ? lent(heap, last) : NULL;
        if (!a || !more)
            return true;
    }
    return outer != 0;
}
/* A walk that has used what was open gets twice as much the next time. All walks together
 * get at most two parts for each turn of the run, so nobody opens much that is not used. */
static bool open_loan(void *loans, PpnHeap *heap, uint64_t number, uint64_t *out) {
    Loans *l = loans;
    const Atom *a = (const Atom *)(uintptr_t)(number << 1);
    uint64_t most = 2 * ppn_turns(l->image), more = 0;
    unsigned i = 0;
    while (i < WALKS && l->walks[i].end != a)
        ++i;
    if (i < WALKS)
        more = 2 * l->walks[i].ahead + 1;
    else
        i = l->next++ % WALKS;
    most = most > l->ahead ? most - l->ahead : 0;
    return open_term(l, heap, a, &l->walks[i], more < most ? more : most, out);
}

/* Whether a clause only goes down a structure and gives it back with something in its place,
 * as append/3 does. For closed inputs the search has a loop that builds such a result where
 * it belongs and leaves no alternatives, see start_output(). A run would open each part. */
static bool copies(Pl *p, const Pred *pred, uint32_t results) {
    if (results != pl_column(pred->arity - 1u))
        return false;
    for (const Link *link = pred->all.first; link; link = link->next) {
        Clause *c = link->clause;
        if (pl_present(p, c) && c->child) {
            const Term *t = raw_arg(c->head, c->input);
            return pl_unique_constructor(c) && !pl_assigned(p, pl_name(t), pl_arity(t));
        }
    }
    return false;
}
static struct PlFunction *compiled(Pl *p, Pred *pred, uint32_t results, bool seen,
                                   Atom *const *given, uint32_t inputs, uint32_t wide) {
    ArenaMark before = arena_mark(&p->scratch);
    Lowering l = {.p = p};
    PpnView *v = &l.view;
    l.versions = pl_raw(&p->scratch, MOST_VERSIONS * sizeof(*l.versions));
    l.names = pl_raw(&p->scratch, MOST_NAMES * sizeof(*l.names));
    v->code = pl_raw(&p->scratch, MOST_CODE * sizeof(*v->code));
    v->args = pl_raw(&p->scratch, MOST_CODE * sizeof(*v->args));
    v->match_ops = pl_raw(&p->scratch, MOST_CODE * sizeof(*v->match_ops));
    v->equations = pl_raw(&p->scratch, MOST_VERSIONS * sizeof(*v->equations));
    v->heads = pl_raw(&p->scratch, MOST_VERSIONS * sizeof(*v->heads));
    /* Calls back into this version disable its use as a cursor.
     * With all-variable columns the last posting is the last clause. */
    l.last_mark = !pred->dynamic && !pred->rigid_columns && pred->all.count > 1;
    version(&l, (Version){.pred = pred, .results = results, .seen = seen});
    for (uint32_t i = 0; i < inputs; ++i) {
        v->args[v->arg_len++] = in(i);
        v->root_argument_types[i] =
            atom_is_plain_integer(given[i]) && !(wide & pl_column(i)) ? PPN_TYPE_INT : PPN_TYPE_TERM;
    }
    emit(&l, (PpnCode){.kind = PPN_TAIL_CALL, .argc = inputs});
    v->root_end = (uint32_t)v->code_len;
    v->root_arguments = v->root_registers = inputs;
    v->open = open_loan;
    /* A mutable argument can own a fresh variable. Deliver a closed
     * result together so that no private tail variable escapes. */
    v->piece_bytes = pl_assigns(p) ? 0 : MOST_BUILT / 8;
    v->most_bytes = p->stack_limit < PL_STACK_LIMIT ? p->stack_limit : PL_STACK_LIMIT;
    lower(&l);
    v->piece_results = l.extends ? (uint32_t)__builtin_popcount(results) : 0;
    char why[256] = "too large";
    bool useful = !l.failed && known_exit(&l) && (!seen || all_in_view(p, pred));
    PpnImage *image = useful ? ppn_compile(v, why, sizeof(why)) : NULL;
    p->run.lent += useful ? COMPILATION : COMPILATION / SHARE;
    bool diagnose = ppn_debug_enabled();
    if (diagnose)
        fprintf(stderr, "prolog: %s/%u %s%s\n", pred->name, pred->arity,
                image ? "compiled" : "not compiled: ", image ? "" : l.failed || useful ? why : "no exit");
    /* The predicate itself, whatever its name means elsewhere, and the goals' names. */
    size_t count = (size_t)l.name_count + 1;
    struct PlFunction *f = malloc(sizeof(*f) + count * sizeof(*f->reads));
    if (!f) {
        ppn_free(image);
        pl_exhausted();
    }
    *f = (struct PlFunction){.next = pred->functions, .later = p->compiled_calls, .image = image,
                             .results = results, .inputs = inputs, .wide = wide, .seen = seen,
                             .copies = copies(p, pred, results), .returns = l.returns, .extends = l.extends,
                             .ground_inputs = l.ground_inputs, .refutes = l.refutes,
                             .last_mark = l.last_mark, .diagnose = diagnose,
                             .definitions = p->definitions, .assigned = pl_assigned_by_now(p),
                             .count = count};
    for (size_t i = 0; i < count; ++i) {
        Meaning name = i ? l.names[i - 1] : (Meaning){.meant = pred};
        const Pred *meant = name.meant;
        f->reads[i] = (Read){name, meant ? meant->revision : 0};
        if (meant && meant->dynamic) {
            f->dynamic = true;
            f->scoped |= (meant->marks & PL_THREAD_LOCAL) != 0;
        }
    }
    if (f->dynamic) {
        f->owner = p->owned.scope;
        f->base = read_base(p);
    }
    pred->functions = p->compiled_calls = f;
    arena_reset(&p->scratch, before);
    return f;
}

/* The term that WORD of the heap stands for. A record that is met again is the same term,
 * so its header then says where that is. */
static Atom *decode(Loans *l, PpnHeap *heap, uint64_t word) {
    typedef struct {
        uint64_t *record;
        Atom *draft;
        uint32_t next, length;
    } Open;
    static const uint64_t DONE = UINT64_C(1) << 63;
    Pl *p = l->p;
    Arena *pool = &p->run.scan->terms;
    Open few[16], *open = few;
    size_t depth = 0, depth_room = 16;
    Atom *a = NULL;
    for (;;) {
        uint64_t *record = ppn_word_is_expression(word) ? &heap->words[word / 8u] : NULL;
        a = NULL;
        if (ppn_word_is_int(word))
            a = pl_integer_atom(p, ppn_word_int(word));
        else if (ppn_word_is_symbol(word) && ppn_word_symbol(word) == EMPTY_LIST)
            a = cetta_term_nil(pool, p->lists);
        else if (ppn_word_is_symbol(word))
            a = atom_symbol_canonical(ppn_word_symbol(word));
        else if (ppn_word_is_loan(word))
            a = pl_settle(p, lent(heap, word));
        else if (record && *record & DONE)
            a = (Atom *)(uintptr_t)(*record & ~DONE);
        else if (record) {
            if (depth == depth_room)
                open = pl_spill(open, few, &depth_room, sizeof(*open));
            uint32_t length = (uint32_t)*record;
            Atom *head = atom_symbol_canonical(ppn_word_symbol(record[1]));
            Atom *draft = head ? atom_expr_builder_begin(pool, length) : NULL;
            if (!draft)
                break;
            draft->expr.elems[0] = head;
            open[depth++] = (Open){record, draft, 1, length};
            word = record[2];
            continue;
        }
        while (a && depth) {
            Open *top = &open[depth - 1];
            top->draft->expr.elems[top->next++] = a;
            if (top->next < top->length) {
                word = top->record[top->next + 1u];
                break;
            }
            a = atom_expr_builder_finish(pool, top->draft);
            if (!a)
                break;
            *top->record = (uint64_t)(uintptr_t)a | DONE;
            --depth;
        }
        if (!a || !depth)
            break;
    }
    if (open != few)
        pl_drop(open);
    return a;
}

static bool interrupted(void *loans) {
    return pl_waiting_event(((Loans *)loans)->p);
}

/* A finished piece may still have open fields filled by the next
 * piece. Follow singleton supports, charging at most
 * the work of this run. A larger support, cycle or scoped skeleton can
 * always be left to the ordinary call. */
static bool independent(Scan *s, const Atom *input, Atom *const *open, uint32_t outputs,
                        uint64_t *work) {
    while (atom_has_vars(input)) {
        VarId id = atom_single_variable_id(input);
        if (!*work || var_id_is_none(id))
            return false;
        for (uint32_t j = 0; j < outputs; ++j)
            if (var_id_eq(id, open[j]->var_id))
                return false;
        --*work;
        BindingValue next = bindings_lookup_value_id(&s->search.bindings.current, id);
        if (binding_value_is_contextual(next))
            return false;
        if (!next.skeleton)
            break;
        input = next.skeleton;
    }
    return true;
}
/* The search runs the call, and so many of the next ones without a question. */
static int refused(Pred *pred) {
    enum { LONGEST = 8 };
    pred->pause = (uint16_t)((1u << pred->refusals) - 1u);
    pred->refusals += pred->refusals < LONGEST;
    return -1;
}
/* Does anybody see whether the calls that are made now leave alternatives? A cleanup
 * whose goal runs does, a check of determinism, and the prompt. But a scope that takes
 * only the first proof cuts them. */
bool pl_alternatives_show(const Pl *p) {
    const Goal *m = p->run.cleanup;
    while (m && m->op != SCOPE_FAIL && m->cleanup.returned)
        m = m->cleanup.outer;
    return p->debug || p->run.determined || (m ? m->op != SCOPE_FAIL : p->prompts);
}
/* A term with no variable occurrences is closed in constant time.
 * A few dereferences also suffice for, e.g., an accumulator seeded by
 * a literal in a program containing setarg/3. Open or cyclic fields
 * and larger unresolved graphs stay with the ordinary search. */
bool pl_known_ground(Pl *p, Atom *a, unsigned *left) {
    if (a->kind == ATOM_VAR)
        a = pl_scan_resolve(p, a);
    if (!atom_has_vars(a))
        return true;
    if (a->kind != ATOM_EXPR || a->expr.len > *left)
        return false;
    *left -= a->expr.len;
    for (uint32_t i = 0; i < a->expr.len; ++i)
        if (!pl_known_ground(p, a->expr.elems[i], left))
            return false;
    return true;
}

/* A finished call returns 1 for success or 0 for failure. PL_TRY_LAST
 * resumes at the entry's final clause. On -1 the search runs the
 * remaining self-call, or the original if nothing was built. */
int pl_run_function(Pl *p, Pred *pred, Atom *const *args, Atom ***remaining) {
    uint32_t arity = pred->arity, results = 0, inputs = 0, outputs = 0;
    if (pred->pause) {
        --pred->pause;
        return -1;
    }
    if (!fits(pred) || p->debug || p->run.counted || p->budget >= 0 || ppn_auto_mode() == PPN_AUTO_OFF)
        return refused(pred);
    Atom *given[PPN_MAX_ARITY], *open[PPN_MAX_ARITY];
    for (uint32_t i = 0; i < arity; ++i) {
        Atom *a = (Atom *)pl_scan_resolve(p, args[i]);
        if (a->kind == ATOM_VAR) {
            for (uint32_t k = 0; k < outputs; ++k)
                if (var_id_eq(open[k]->var_id, a->var_id))
                    return refused(pred);
            if (pl_is_awaited(p, a))
                return -1;
            open[outputs++] = a;
            results |= pl_column(i);
        } else
            given[inputs++] = a;
    }
    bool seen = pl_alternatives_show(p);
    /* A delayed argument excludes this occurrence only. It says
     * nothing about the next call, which may have a closed input
     * again. No compiled work was attempted to charge against it. */
    if (seen && pl_can_wake(p, args, arity))
        return -1;
    struct PlFunction **at = &pred->functions;
    while (*at && ((*at)->results != results || (*at)->seen != seen))
        at = &(*at)->next;
    struct PlFunction *f = *at;
    bool closed = !eager() && (f ? f->copies : copies(p, pred, results));
    for (uint32_t i = 0; closed && i < inputs; ++i)
        closed = !atom_has_vars(given[i]);
    if (closed)
        return -1;
    uint32_t wide = f ? f->wide : 0;
    bool narrow = false;
    for (uint32_t i = 0; f && f->image && i < inputs; ++i)
        if (ppn_argument_type(f->image, i) == PPN_TYPE_INT && !atom_is_plain_integer(given[i])) {
            narrow = true;
            wide |= pl_column(i);
        }
    if (narrow) {
        if (!can_afford(p))
            return refused(pred);
        *at = f->next;
        forget(p, f);
        f = compiled(p, pred, results, seen, given, inputs, wide);
    } else if (!f || !current(p, f)) {
        if (f) {
            *at = f->next;
            forget(p, f);
            pred->changes += pred->changes < MOST_CHANGES;
        }
        if (!warm(p, pred))
            return -1;
        pred->warmth = 0;
        f = compiled(p, pred, results, seen, given, inputs, wide);
    }
    if (!f->image || (f->saved <= 0 && !can_afford(p)))
        return refused(pred);
    /* A possible write to an unknown shape requires a closed result
     * throughout. An input containing an output can also form a cycle. */
    bool ground = f->ground_inputs ||
                  (outputs && (p->cycles != CETTA_CYCLE_CLOSE || p->assigned.open_from));
    if (ground) {
        unsigned left = PL_GROUND_LOOK;
        for (uint32_t i = 0; i < inputs; ++i) {
            /* A field can hold a ground value now and a different
             * value on retry after nb_setarg/3. Only a run that did
             * not refute alternatives may use its current contents. */
            if (f->refutes && pl_assigns(p) && atom_has_vars(given[i]))
                return refused(pred);
            if (!pl_known_ground(p, given[i], &left))
                return refused(pred);
        }
    }
    Loans loans = {.p = p, .image = f->image, .ground_inputs = ground};
    uint64_t words[PPN_MAX_ARITY], word = 0;
    PpnType type = PPN_TYPE_UNKNOWN;
    PpnHeap *heap = ppn_begin(f->image);
    /* The search can drop what nobody reads of a result while it is made. A run that puts
     * a result together on its way back can't, so it leaves large ones to the search. */
    if (f->returns)
        ppn_limit(f->image, MOST_BUILT, MOST_BUILT);
    bool ok = true;
    for (uint32_t i = 0, k = 0; ok && i < arity; ++i) {
        if (results & pl_column(i))
            continue;
        if (ppn_argument_type(f->image, k) == PPN_TYPE_INT)
            words[k] = (uint64_t)given[k]->ground.ival;
        else {
            ok = word_of(&loans, heap, given[k], &words[k]);
            /* The heads look at it at once. */
            if (ok && ppn_word_is_loan(words[k]) && pred->rigid_columns & UINT64_C(1) << i &&
                open_term(&loans, heap, lent(heap, words[k]), &loans.walks[k % WALKS], 0, &word))
                ppn_heap_open(heap, words[k], word);
        }
        ++k;
    }
    PpnRunResult how = ok ? ppn_run(f->image, words, inputs, interrupted, &loans, &word, &type)
                          : PPN_RUN_DECLINED;
    /* Only the fresh run's decline can transfer a prefix. A failed
     * conversion, cancellation or suspension must re-enter normally. */
    bool last = ok && how == PPN_RUN_DECLINED && f->last_mark &&
                ppn_turns(f->image) && ppn_marked(f->image, FINAL_CLAUSE) &&
                (seen || !pl_can_wake(p, args, arity));
    /* Check freedom beside the inputs before publishing anything, even
     * when the entire result fits in one piece. The run is still private. */
    if (f->extends && (how == PPN_RUN_PIECE || how == PPN_RUN_ANSWER || how == PPN_RUN_EMPTY)) {
        uint64_t work = ppn_turns(f->image);
        for (uint32_t i = 0; i < inputs; ++i)
            if (!independent(p->run.scan, given[i], open, outputs, &work)) {
                how = PPN_RUN_DECLINED;
                break;
            }
    }
    Atom **more = NULL;
    uint64_t prefixes[PPN_MAX_ARITY];
    if (how == PPN_RUN_PIECE) {
        how = PPN_RUN_DECLINED;
        if (outputs && !pl_assigns(p) && !pl_waits(p)) {
            Arena *pool = &p->run.scan->terms;
            Atom *holes[PPN_MAX_ARITY];
            PlMade made = {0};
            for (uint32_t j = 0; j < outputs; ++j) {
                holes[j] = pl_new_variable(p, pool, &made);
                if (!ppn_heap_loan(heap, (uint64_t)(uintptr_t)holes[j] >> 1u, &prefixes[j]))
                    pl_exhausted();
            }
            const uint64_t *next = ppn_finish_piece(f->image, prefixes, outputs);
            if (next) {
                more = pl_raw(pool, arity * sizeof(*more));
                how = PPN_RUN_ANSWER;
                for (uint32_t i = 0, j = 0, k = 0; i < arity; ++i) {
                    more[i] = results & pl_column(i) ? holes[j++] : decode(&loans, heap, next[k++]);
                    if (!more[i]) {
                        how = PPN_RUN_DECLINED;
                        break;
                    }
                }
            }
        }
    }
    Atom *values[PPN_MAX_ARITY];
    if (how == PPN_RUN_ANSWER && outputs) {
        const uint64_t *elements = &word;
        uint32_t length = 1;
        if (type == PPN_TYPE_INT)
            values[0] = pl_integer_atom(p, (int64_t)word);
        else {
            if (more)
                elements = prefixes;
            else if (outputs > 1 && (!ppn_heap_read(heap, word, &length, &elements) || length != outputs))
                how = PPN_RUN_DECLINED;
            for (uint32_t i = 0; how == PPN_RUN_ANSWER && i < outputs; ++i)
                if (type != PPN_TYPE_TERM || !(values[i] = decode(&loans, heap, elements[i])))
                    how = PPN_RUN_DECLINED;
        }
    }
    bool marked = f->seen && ppn_marked(f->image, VISIBLE_CHOICE);
    ppn_rest(f->image);
    int64_t turns = (int64_t)ppn_turns(f->image);
    if (!last && how != PPN_RUN_ANSWER && how != PPN_RUN_EMPTY) {
        f->saved -= turns;
        p->run.lent += RUN + TURN * turns + LOAN * (int64_t)loans.count;
        enum { SHORT = 1000 };
        return eager() && turns < SHORT ? -1 : refused(pred);
    }
    f->saved += turns;
    /* They count as steps, which a program can ask for, though they cost less. */
    p->run.steps += (uint64_t)turns;
    p->run.lent += (STEP - TURN) / SHARE * turns;
    pred->refusals = 0;
    if (f->diagnose && (last || how == PPN_RUN_EMPTY))
        fprintf(stderr, "prolog: %s/%u %s\n", pred->name, arity,
                last ? "resume last clause" : "proved failure");
    if (last)
        return PL_TRY_LAST;
    if (how == PPN_RUN_EMPTY)
        return 0;
    if (marked)
        pl_choice(p, pl_goal(p, FAIL, NULL, p->run.step_handler, p->run.depth));
    for (uint32_t i = 0; i < outputs; ++i)
        if (!meet(p, open[i], values[i]))
            return 0;
    if (more) {
        *remaining = more;
        return -1;
    }
    return 1;
}
