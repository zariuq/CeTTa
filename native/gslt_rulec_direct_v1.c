/*
 * The C target of the direct GSLT compilers: the selected modes of a closed
 * entry residual as a rule module of rulec's IR (its core rows, the wire, and
 * its binding table), which rulec (tools/rulec/compiler) compiles to C.
 *
 * A GSLT relation is a moded Horn relation over atoms.  The module has one
 * data sort, Term, holding every atom in rulec's atoms representation
 * (constructor applications on the heap, integers as immediates, strings and
 * other symbols as byte strings).  Its constructors are named as the atoms
 * are spelled: (OP N) for an application of the symbol OP to N arguments, a
 * symbol's name, an integer's decimal digits, a string in quotes; and
 * "other integer", "other string", "other symbol", "other expression" for
 * the atoms that are none of these (a value of an input the rules never
 * mention).  Every operator of the composition is a constructor (OP N).
 * When the composition has langdef's source list, (cons (cp N) ...) ending in
 * nil, the run's source is a value of Term read through cursors (rulec's
 * atoms-source): a file is read as that list without building it.
 *
 * Each selected mode R:BITS (one bit per argument, 1 for an input) is a
 * judgment R:BITS of its inputs.  Its result is its one output (sort Term),
 * the tuple "R:BITS answer" of its outputs (a sort of that name), or yes
 * (sort Unit) when it has none.  A rule L of R read in mode R:BITS is the
 * rule "L:BITS" (L#INDEX:BITS when L names several rules):
 *
 *   R:BITS(head input patterns) ~> head output terms
 *
 * with the body's goals as premises in written order.  A goal (K A ...) of a
 * relation is called in the mode its arguments' groundness selects (the
 * analysis's): K:B(inputs) ~> outputs, a pattern.  A goal of a ground
 * relation (a capability) is a query of that relation, every argument bound,
 * which the binding table answers by a test component of the atoms
 * representation (the C dialect's realization of the shared ground
 * relations, fixed here as tcalc's and PeTTa's are for theirs).  Where a
 * variable occurs again in a left side, or twice in one target where it is
 * not yet bound, the later occurrence is a fresh variable that a query of
 * gslt:same (term-equal) compares with it.
 *
 * Every selected mode is declared a judgment (a mode of a relation without
 * rules has none, and no answer).  An admitted entry (petta-direct
 * --admission-language, --admission-entry) is the judgment
 * gslt:admitted-entry:MODE of a language and the input: the PeTTa target runs
 * the family the admission's domains specialize when the language service
 * admits the input, the ordinary one otherwise, and both give the same
 * answers; rulec's analysis does not read the domains, so both families are
 * these procedures, and the admitted entry runs the entry on its input.  rulec infers each judgment's determinism
 * (det, semidet, nondet) and compiles it; a nondet judgment gives its
 * answers to a success continuation.
 *
 * Refused, with the reason: a premise of a ground relation C has no
 * realization of, or whose arguments the premises before it leave unbound;
 * a head output the rule leaves unbound (an answer with an unknown, which no
 * GSLT rule means); an expression whose head is not a symbol, and a float,
 * in a rule; a string holding a NUL byte; and a constructor name that two
 * different atoms would spell alike.
 */
#include "gslt_direct_internal_v1.h"
#include "src/parser.h"
#include "src/symbol.h"

#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---- Output ---------------------------------------------------------------- */

typedef struct {
    uint8_t *bytes;
    size_t len, cap;
    bool nomem;
} RBufV1;

static void rb_put(RBufV1 *b, const char *text, size_t n) {
    if (b->nomem) return;
    if (b->len + n + 1u > b->cap) {
        size_t cap = b->cap ? b->cap * 2u : 65536u;
        while (cap < b->len + n + 1u) cap *= 2u;
        uint8_t *grown = realloc(b->bytes, cap);
        if (!grown) { b->nomem = true; return; }
        b->bytes = grown;
        b->cap = cap;
    }
    memcpy(b->bytes + b->len, text, n);
    b->len += n;
    b->bytes[b->len] = 0;
}

static void rb_puts(RBufV1 *b, const char *text) { rb_put(b, text, strlen(text)); }

static void rb_printf(RBufV1 *b, const char *format, ...) {
    char small[512];
    va_list args;
    va_start(args, format);
    int n = vsnprintf(small, sizeof small, format, args);
    va_end(args);
    if (n < 0) { b->nomem = true; return; }
    if ((size_t)n < sizeof small) { rb_put(b, small, (size_t)n); return; }
    char *big = malloc((size_t)n + 1u);
    if (!big) { b->nomem = true; return; }
    va_start(args, format);
    vsnprintf(big, (size_t)n + 1u, format, args);
    va_end(args);
    rb_put(b, big, (size_t)n);
    free(big);
}

/* a string of the wire: quoted, with " \ and newline escaped */
static void rb_wire_string(RBufV1 *b, const char *s, size_t n) {
    rb_put(b, "\"", 1u);
    for (size_t i = 0; i < n; i++) {
        if (s[i] == '"' || s[i] == '\\') { rb_put(b, "\\", 1u); rb_put(b, &s[i], 1u); }
        else if (s[i] == '\n') rb_put(b, "\\n", 2u);
        else rb_put(b, &s[i], 1u);
    }
    rb_put(b, "\"", 1u);
}

static bool rulec_error(char *error, size_t cap, const char *format, ...) {
    if (error && cap) {
        va_list args;
        va_start(args, format);
        vsnprintf(error, cap, format, args);
        va_end(args);
    }
    return false;
}

static char *str_printf(const char *format, ...) {
    va_list args;
    va_start(args, format);
    int n = vsnprintf(NULL, 0, format, args);
    va_end(args);
    if (n < 0) return NULL;
    char *s = malloc((size_t)n + 1u);
    if (!s) return NULL;
    va_start(args, format);
    vsnprintf(s, (size_t)n + 1u, format, args);
    va_end(args);
    return s;
}

/* ---- The C dialect's realization of the shared ground relations -------------
 * Each a test component of rulec's atoms representation (rc_atoms.h).  On
 * integers they are the relations of the PeTTa realization
 * (cetta_petta_ground_integer_relations_v1.metta). */

typedef struct {
    const char *name;
    size_t arity;
    const char *component;
    const char *why;
} GroundRelationV1;

static const GroundRelationV1 ground_relations[] = {
    {"different", 2u, "term-different",
     "the shared structural disequality of ground terms (ground_relations_v1.metta): two atoms differ"},
    {"head-apart", 2u, "head-apart",
     "two expressions headed by different symbols (lib/host_terms.metta)"},
    {"ground-integer-less", 2u, "int-less",
     "a < b on the builtin-integer carrier, as cetta_petta_ground_integer_relations_v1.metta realizes it"},
    {"ground-integer-not-less", 2u, "int-not-less",
     "b <= a on the builtin-integer carrier, as cetta_petta_ground_integer_relations_v1.metta realizes it"},
    {"ground-integer-gap", 2u, "int-gap",
     "a + 1 < b on the builtin-integer carrier, as cetta_petta_ground_integer_relations_v1.metta realizes it"},
    {"ground-integer-no-gap", 2u, "int-no-gap",
     "b <= a + 1 on the builtin-integer carrier, as cetta_petta_ground_integer_relations_v1.metta realizes it"},
    {"ground-unicode-scalar", 1u, "unicode-scalar",
     "0 <= a < 55296 or 57343 < a <= 1114111, as cetta_petta_ground_integer_relations_v1.metta realizes it"},
    {"ground-non-unicode-scalar", 1u, "non-unicode-scalar",
     "a < 0, 1114111 < a, or 55296 <= a <= 57343, as cetta_petta_ground_integer_relations_v1.metta realizes it"},
};

static const GroundRelationV1 *ground_relation(const char *name, size_t arity) {
    for (size_t i = 0; i < sizeof ground_relations / sizeof *ground_relations; i++)
        if (ground_relations[i].arity == arity && strcmp(ground_relations[i].name, name) == 0)
            return &ground_relations[i];
    return NULL;
}

#define SAME_RELATION "gslt:same"

/* ---- Names -------------------------------------------------------------------
 * Constructors and judgments share rulec's namespace: a name is recorded with
 * what it stands for, and a second spelling of a name for something else is
 * refused. */

typedef struct {
    char *name;
    int kind;          /* NAME_* */
    char *sort;        /* the sort the constructor belongs to */
    size_t arity;
} NameV1;

enum { NAME_SYMBOL, NAME_EXPRESSION, NAME_INTEGER, NAME_STRING, NAME_OTHER, NAME_JUDGMENT, NAME_ANSWER, NAME_YES };

typedef struct {
    NameV1 *items;
    size_t len, cap;
    size_t *slot;      /* open addressing over items, by name */
    size_t slots;
} NamesV1;

static uint64_t name_hash(const char *s) {
    uint64_t h = 1469598103934665603ull;
    while (*s) { h ^= (uint8_t)*s++; h *= 1099511628211ull; }
    return h;
}

static long names_find(const NamesV1 *ns, const char *name) {
    if (!ns->slots) return -1;
    for (size_t i = name_hash(name) & (ns->slots - 1u);; i = (i + 1u) & (ns->slots - 1u)) {
        if (ns->slot[i] == 0) return -1;
        if (strcmp(ns->items[ns->slot[i] - 1u].name, name) == 0) return (long)(ns->slot[i] - 1u);
    }
}

static bool names_rehash(NamesV1 *ns) {
    size_t slots = ns->slots ? ns->slots * 2u : 1024u;
    size_t *slot = calloc(slots, sizeof *slot);
    if (!slot) return false;
    for (size_t k = 0; k < ns->len; k++)
        for (size_t i = name_hash(ns->items[k].name) & (slots - 1u);; i = (i + 1u) & (slots - 1u))
            if (slot[i] == 0) { slot[i] = k + 1u; break; }
    free(ns->slot);
    ns->slot = slot;
    ns->slots = slots;
    return true;
}

/* records NAME (owned) as KIND of SORT; true when it is new or already that */
static bool names_add(NamesV1 *ns, char *name, int kind, const char *sort, size_t arity,
                      char *error, size_t error_size) {
    long at = names_find(ns, name);
    if (at >= 0) {
        bool same = ns->items[at].kind == kind && ns->items[at].arity == arity && strcmp(ns->items[at].sort, sort) == 0;
        free(name);
        return same || rulec_error(error, error_size, "rulec-direct: the name %s is spelled by two different things",
                                   ns->items[at].name);
    }
    char *owned_sort = str_printf("%s", sort);
    if (!owned_sort) { free(name); return rulec_error(error, error_size, "rulec-direct: out of memory"); }
    if (ns->len == ns->cap) {
        size_t cap = ns->cap ? ns->cap * 2u : 256u;
        NameV1 *grown = realloc(ns->items, cap * sizeof *grown);
        if (!grown) { free(name); free(owned_sort); return rulec_error(error, error_size, "rulec-direct: out of memory"); }
        ns->items = grown;
        ns->cap = cap;
    }
    if (2u * (ns->len + 1u) > ns->slots && !names_rehash(ns)) {
        free(name);
        free(owned_sort);
        return rulec_error(error, error_size, "rulec-direct: out of memory");
    }
    ns->items[ns->len] = (NameV1){name, kind, owned_sort, arity};
    for (size_t i = name_hash(name) & (ns->slots - 1u);; i = (i + 1u) & (ns->slots - 1u))
        if (ns->slot[i] == 0) { ns->slot[i] = ns->len + 1u; break; }
    ns->len++;
    return true;
}

/* a copy of NS (a trial adds to it alone) */
static bool names_copy(NamesV1 *out, const NamesV1 *ns) {
    *out = (NamesV1){0};
    out->items = malloc((ns->cap ? ns->cap : 1u) * sizeof *out->items);
    out->slot = calloc(ns->slots ? ns->slots : 1u, sizeof *out->slot);
    if (!out->items || !out->slot) { free(out->items); free(out->slot); *out = (NamesV1){0}; return false; }
    for (size_t i = 0; i < ns->len; i++)
        out->items[i] = (NameV1){str_printf("%s", ns->items[i].name), ns->items[i].kind,
                                 str_printf("%s", ns->items[i].sort), ns->items[i].arity};
    if (ns->slots) memcpy(out->slot, ns->slot, ns->slots * sizeof *out->slot);
    out->len = ns->len;
    out->cap = ns->cap ? ns->cap : 1u;
    out->slots = ns->slots;
    return true;
}

static void names_free(NamesV1 *ns) {
    for (size_t i = 0; i < ns->len; i++) { free(ns->items[i].name); free(ns->items[i].sort); }
    free(ns->items);
    free(ns->slot);
}


/* the constructor name of a data atom (not a variable): NULL with *error set
 * when it has none */
static char *atom_ctor_name(const Atom *t, int *kind, size_t *arity, char *error, size_t error_size) {
    *arity = 0;
    switch (t->kind) {
    case ATOM_SYMBOL:
        *kind = NAME_SYMBOL;
        return str_printf("%s", atom_name_cstr((Atom *)t));
    case ATOM_GROUNDED:
        if (t->ground.gkind == GV_INT) {
            *kind = NAME_INTEGER;
            return str_printf("%lld", (long long)t->ground.ival);
        }
        if (t->ground.gkind == GV_STRING) {
            if (memchr(t->ground.sval, 0, t->ground.slen)) {
                rulec_error(error, error_size, "rulec-direct: a string of the rules holds a NUL byte");
                return NULL;
            }
            *kind = NAME_STRING;
            return str_printf("\"%.*s\"", (int)t->ground.slen, t->ground.sval);
        }
        {
            Arena scratch;
            arena_init(&scratch);
            char *txt = atom_to_string(&scratch, (Atom *)t);
            rulec_error(error, error_size, "rulec-direct: a grounded value of the rules other than an integer or a string: %s", txt ? txt : "?");
            arena_free(&scratch);
        }
        return NULL;
    case ATOM_EXPR:
        if (t->expr.len == 0u) {   /* the empty expression's literal */
            *kind = NAME_OTHER;
            return str_printf("()");
        }
        if (t->expr.elems[0]->kind != ATOM_SYMBOL || cetta_gslt_source_variable_v1(t->expr.elems[0])) {
            rulec_error(error, error_size, "rulec-direct: an expression of the rules whose head is not a symbol");
            return NULL;
        }
        *kind = NAME_EXPRESSION;
        *arity = (size_t)t->expr.len - 1u;
        return str_printf("(%s %zu)", atom_name_cstr(t->expr.elems[0]), *arity);
    default:
        rulec_error(error, error_size, "rulec-direct: a term form C has no spelling of");
        return NULL;
    }
}

/* every constructor of a term of the rules */
static bool collect_ctors(NamesV1 *ns, const Atom *t, char *error, size_t error_size) {
    if (cetta_gslt_source_variable_v1(t)) return true;
    int kind;
    size_t arity;
    char *name = atom_ctor_name(t, &kind, &arity, error, error_size);
    if (!name || !names_add(ns, name, kind, "Term", arity, error, error_size)) return false;
    if (t->kind == ATOM_EXPR)
        for (CettaExprIndex i = 1; i < t->expr.len; i++)
            if (!collect_ctors(ns, t->expr.elems[i], error, error_size)) return false;
    return true;
}

/* ---- Variables ------------------------------------------------------------- */

typedef struct {
    const char **name;   /* GSLT names, then the fresh ones (owned) */
    bool *owned;
    bool *bound;
    size_t len, cap;
} VarsV1;

static long vars_find(const VarsV1 *v, const char *name) {
    for (size_t i = 0; i < v->len; i++)
        if (strcmp(v->name[i], name) == 0) return (long)i;
    return -1;
}

static long vars_add(VarsV1 *v, const char *name, bool owned) {
    if (v->len == v->cap) {
        size_t cap = v->cap ? v->cap * 2u : 16u;
        const char **n = realloc(v->name, cap * sizeof *n);
        if (n) v->name = n;
        bool *o = realloc(v->owned, cap * sizeof *o);
        if (o) v->owned = o;
        bool *b = realloc(v->bound, cap * sizeof *b);
        if (b) v->bound = b;
        if (!n || !o || !b) return -1;
        v->cap = cap;
    }
    v->name[v->len] = name;
    v->owned[v->len] = owned;
    v->bound[v->len] = false;
    return (long)v->len++;
}

static void vars_free(VarsV1 *v) {
    for (size_t i = 0; i < v->len; i++)
        if (v->owned[i]) free((char *)v->name[i]);
    free(v->name);
    free(v->owned);
    free(v->bound);
    *v = (VarsV1){0};
}

static bool term_ground(const VarsV1 *v, const Atom *t) {
    if (cetta_gslt_source_variable_v1(t)) {
        long i = vars_find(v, cetta_gslt_source_variable_name_v1(t));
        return i >= 0 && v->bound[i];
    }
    if (t->kind != ATOM_EXPR) return true;
    for (CettaExprIndex i = 1; i < t->expr.len; i++)
        if (!term_ground(v, t->expr.elems[i])) return false;
    return true;
}

/* ---- Patterns ----------------------------------------------------------------
 * A term written as a pattern of the wire.  In a pattern that binds (a left
 * side, a target), a variable met earlier in the same pattern, or bound
 * before a left side, is a fresh variable tested equal to it (a query of
 * gslt:same the reading adds to `same`); a variable a target meets that was
 * bound before the target is rulec's equality test; others become bound. */

typedef struct {
    RBufV1 *out;
    VarsV1 *vars;
    RBufV1 *same;        /* queries of gslt:same the pattern needs, each " (LCons (RelationQuery ...)" */
    size_t nsame;
    size_t fresh;
    bool binds;
    bool *before;        /* the variables bound when the pattern began */
    size_t nbefore;
    bool used_same;      /* some rule queries gslt:same */
    char *error;
    size_t error_size;
} PatV1;

/* starts a pattern: remembers what is bound */
static bool pattern_begin(PatV1 *x, bool binds) {
    x->binds = binds;
    free(x->before);
    x->nbefore = x->vars->len;
    x->before = malloc((x->nbefore ? x->nbefore : 1u) * sizeof *x->before);
    if (!x->before) return rulec_error(x->error, x->error_size, "rulec-direct: out of memory");
    if (x->nbefore) memcpy(x->before, x->vars->bound, x->nbefore * sizeof *x->before);
    return true;
}

static bool write_pattern(PatV1 *x, const Atom *t, bool target_eqv) {
    RBufV1 *b = x->out;
    if (cetta_gslt_source_variable_v1(t)) {
        const char *name = cetta_gslt_source_variable_name_v1(t);
        long i = vars_find(x->vars, name);
        if (!x->binds) {
            if (i < 0 || !x->vars->bound[i])
                return rulec_error(x->error, x->error_size, "rulec-direct: the variable ?%s is read before it is bound", name);
            rb_puts(b, "(FVar ");
            rb_wire_string(b, name, strlen(name));
            rb_puts(b, ")");
            return true;
        }
        if (i < 0) {
            i = vars_add(x->vars, name, false);
            if (i < 0) return rulec_error(x->error, x->error_size, "rulec-direct: out of memory");
        }
        /* a target compares a variable bound before it (rulec's equality test); a variable met again
         * inside the pattern, or again in a left side, is a fresh one compared with it */
        bool earlier = (size_t)i < x->nbefore && x->before[i];
        if (x->vars->bound[i] && target_eqv && earlier) {
            rb_puts(b, "(FVar ");
            rb_wire_string(b, name, strlen(name));
            rb_puts(b, ")");
            return true;
        }
        if (x->vars->bound[i]) {
            char *fresh = str_printf("%%same%zu", x->fresh++);
            long f = fresh ? vars_add(x->vars, fresh, true) : -1;
            if (f < 0) { free(fresh); return rulec_error(x->error, x->error_size, "rulec-direct: out of memory"); }
            x->vars->bound[f] = true;
            rb_puts(b, "(FVar ");
            rb_wire_string(b, fresh, strlen(fresh));
            rb_puts(b, ")");
            rb_puts(x->same, " (LCons (RelationQuery \"" SAME_RELATION "\" (LCons (FVar ");
            rb_wire_string(x->same, name, strlen(name));
            rb_puts(x->same, ") (LCons (FVar ");
            rb_wire_string(x->same, fresh, strlen(fresh));
            rb_puts(x->same, ") LNil)))");
            x->nsame++;
            x->used_same = true;
            return true;
        }
        x->vars->bound[i] = true;
        rb_puts(b, "(FVar ");
        rb_wire_string(b, name, strlen(name));
        rb_puts(b, ")");
        return true;
    }
    int kind;
    size_t arity;
    char *name = atom_ctor_name(t, &kind, &arity, x->error, x->error_size);
    if (!name) return false;
    rb_puts(b, "(PApp ");
    rb_wire_string(b, name, strlen(name));
    free(name);
    rb_puts(b, " ");
    size_t closes = 0;
    if (t->kind == ATOM_EXPR)
        for (CettaExprIndex i = 1; i < t->expr.len; i++) {
            rb_puts(b, "(LCons ");
            if (!write_pattern(x, t->expr.elems[i], target_eqv)) return false;
            rb_puts(b, " ");
            closes++;
        }
    rb_puts(b, "LNil");
    for (size_t i = 0; i < closes; i++) rb_puts(b, ")");
    rb_puts(b, ")");
    return true;
}

/* a constructor of the module applied to the patterns written by `kids` */
static void write_app_open(RBufV1 *b, const char *ctor) {
    rb_puts(b, "(PApp ");
    rb_wire_string(b, ctor, strlen(ctor));
    rb_puts(b, " ");
}

/* ---- Modes ------------------------------------------------------------------ */

static bool has_operator(const DirectOperatorsV1 *ops, const char *name, size_t arity) {
    for (size_t i = 0; i < ops->len; i++)
        if (ops->items[i].arity == arity && strcmp(ops->items[i].name, name) == 0) return true;
    return false;
}

static bool push_operator(DirectOperatorsV1 *ops, const char *name, size_t arity) {
    if (has_operator(ops, name, arity)) return true;
    if (ops->len == ops->cap) {
        size_t cap = ops->cap ? ops->cap * 2u : 32u;
        DirectOperatorV1 *grown = realloc(ops->items, cap * sizeof *grown);
        if (!grown) return false;
        ops->items = grown;
        ops->cap = cap;
    }
    ops->items[ops->len++] = (DirectOperatorV1){.name = name, .arity = arity};
    return true;
}

static const DirectBindingModeV1 *selected_mode(const DirectBindingModesV1 *modes, const char *relation,
                                                size_t arity, const uint8_t *input) {
    for (size_t i = 0; i < modes->len; i++) {
        const DirectBindingModeV1 *m = &modes->items[i];
        if (m->selected && m->arity == arity && strcmp(m->relation, relation) == 0 &&
            (arity == 0u || memcmp(m->input_ground, input, arity) == 0))
            return m;
    }
    return NULL;
}

static size_t mode_outputs(const DirectBindingModeV1 *m) {
    size_t n = 0;
    for (size_t i = 0; i < m->arity; i++) n += !m->input_ground[i];
    return n;
}

/* R:BITS */
static char *mode_name(const DirectBindingModeV1 *m) {
    char *s = malloc(strlen(m->relation) + m->arity + 2u);
    if (!s) return NULL;
    size_t n = strlen(m->relation);
    memcpy(s, m->relation, n);
    s[n++] = ':';
    for (size_t i = 0; i < m->arity; i++) s[n++] = m->input_ground[i] ? '1' : '0';
    s[n] = 0;
    return s;
}

/* the result sort and its constructor (the tuple's, or yes) of a mode */
static const char *mode_sort(const DirectBindingModeV1 *m, const char *name, char *buf, size_t cap) {
    size_t outs = mode_outputs(m);
    if (outs == 0u) return "Unit";
    if (outs == 1u) return "Term";
    snprintf(buf, cap, "%s answer", name);
    return buf;
}

typedef struct {
    char *name;       /* judgment name: REL:BITS */
    char *c_fn;       /* C function name: rc_ext_<sanitized>_<BITS> */
    const char *rel;
    const char *bits;
    size_t arity;
    const char *function;  /* compiled from this MeTTa function (the C target's functions), or NULL */
} ExtCapV1;

typedef struct {
    ExtCapV1 *items;
    size_t len, cap;
} ExtCapsV1;

static const DirectOperatorV1 *find_capability(const DirectOperatorsV1 *caps, const char *name, size_t arity) {
    if (!caps) return NULL;
    for (size_t i = 0; i < caps->len; i++)
        if (caps->items[i].arity == arity && strcmp(caps->items[i].name, name) == 0)
            return &caps->items[i];
    return NULL;
}

static char *ext_cap_c_name(const char *rel, const char *bits) {
    RBufV1 b = {0};
    rb_puts(&b, "rc_ext_");
    for (const char *p = rel; *p; p++) {
        unsigned char ch = (unsigned char)*p;
        if ((ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9'))
            rb_put(&b, p, 1u);
        else if (ch == '-')
            rb_put(&b, "_", 1u);
        else if (ch == ':')
            rb_puts(&b, "__");
        else
            rb_printf(&b, "_x%02x", ch);
    }
    rb_put(&b, "_", 1u);
    rb_puts(&b, bits);
    if (b.nomem) { free(b.bytes); return NULL; }
    return (char *)b.bytes;
}

static bool ext_caps_add(ExtCapsV1 *ec, NamesV1 *names, const char *rel, size_t arity,
                         const char *bits, const char *jname, const char *function, char *error, size_t error_size) {
    for (size_t i = 0; i < ec->len; i++)
        if (strcmp(ec->items[i].name, jname) == 0) return true;
    size_t outs = 0;
    for (size_t i = 0; i < arity; i++) outs += bits[i] == '0';
    size_t ins = arity - outs;
    char sb[512];
    const char *sort = outs == 0u ? "Unit" : outs == 1u ? "Term" : (snprintf(sb, sizeof sb, "%s answer", jname), sb);
    if (outs > 1u) {
        char *t = str_printf("%s", sort);
        if (!t || !names_add(names, t, NAME_ANSWER, sort, outs, error, error_size)) return false;
    }
    char *jn = str_printf("%s", jname);
    if (!jn || !names_add(names, jn, NAME_JUDGMENT, sort, ins, error, error_size)) return false;
    char *c_fn = ext_cap_c_name(rel, bits);
    if (!c_fn) return rulec_error(error, error_size, "rulec-direct: out of memory");
    for (size_t suffix = 2u;; suffix++) {
        bool clash = false;
        for (size_t i = 0; i < ec->len; i++)
            if (strcmp(ec->items[i].c_fn, c_fn) == 0) { clash = true; break; }
        if (!clash) break;
        char *alt = str_printf("%s_%zu", c_fn, suffix);
        free(c_fn);
        c_fn = alt;
        if (!c_fn) return rulec_error(error, error_size, "rulec-direct: out of memory");
    }
    char *owned_name = str_printf("%s", jname);
    if (!owned_name) { free(c_fn); return rulec_error(error, error_size, "rulec-direct: out of memory"); }
    if (ec->len == ec->cap) {
        size_t cap = ec->cap ? ec->cap * 2u : 32u;
        ExtCapV1 *grown = realloc(ec->items, cap * sizeof *grown);
        if (!grown) { free(c_fn); free(owned_name); return rulec_error(error, error_size, "rulec-direct: out of memory"); }
        ec->items = grown;
        ec->cap = cap;
    }
    ec->items[ec->len++] = (ExtCapV1){.name = owned_name, .c_fn = c_fn, .rel = rel, .bits = bits, .arity = arity,
                                      .function = function};
    return true;
}

static void ext_caps_free(ExtCapsV1 *ec) {
    for (size_t i = 0; i < ec->len; i++) { free(ec->items[i].name); free(ec->items[i].c_fn); }
    free(ec->items);
}

/* ---- The reading of one rule in one mode ------------------------------------- */

typedef struct {
    const DirectRulesV1 *rules;
    const DirectBindingModesV1 *modes;
    const DirectOperatorsV1 *heads;          /* relations with rules */
    const DirectOperatorsV1 *capabilities;
    const DirectOperatorsV1 *moded_caps;     /* capabilities with declared modes (modes->capabilities) */
    DirectOperatorsV1 *queried;              /* ground relations the module queries */
    NamesV1 *names;                          /* constructor/judgment namespace (extended on used ext caps) */
    ExtCapsV1 *ext_caps;                     /* used moded external capabilities */
    bool *used_same;                         /* some rule queries gslt:same */
    bool functions;                          /* capabilities realized by a function are compiled from it */
    char *error;
    size_t error_size;
} ReadingV1;

/* writes the wire row of RULE read in mode M into OUT */
static bool read_rule(ReadingV1 *x, const DirectRuleV1 *rule, size_t rule_index, const DirectBindingModeV1 *m,
                      RBufV1 *out) {
    const Atom *head = rule->head, *body = rule->body;
    VarsV1 vars = {0};
    RBufV1 lhs = {0}, prem = {0}, same = {0}, rhs = {0};
    size_t nprem = 0;
    bool ok = false;
    char *mname = mode_name(m);
    if (!mname) { rulec_error(x->error, x->error_size, "rulec-direct: out of memory"); goto done; }
    PatV1 px;
    px = (PatV1){.vars = &vars, .same = &same, .error = x->error, .error_size = x->error_size};
    /* the left side: the head's input patterns */
    px.out = &lhs;
    if (!pattern_begin(&px, true)) goto done;
    write_app_open(&lhs, mname);
    size_t closes = 0;
    for (size_t a = 0; a < m->arity; a++) {
        if (!m->input_ground[a]) continue;
        rb_puts(&lhs, "(LCons ");
        if (!write_pattern(&px, head->expr.elems[a + 1u], false)) goto done;
        rb_puts(&lhs, " ");
        closes++;
    }
    rb_puts(&lhs, "LNil");
    for (size_t i = 0; i < closes; i++) rb_puts(&lhs, ")");
    rb_puts(&lhs, ")");
    /* equalities of the left side first, then the goals */
    rb_put(&prem, same.len ? (const char *)same.bytes : "", same.len);
    nprem += px.nsame;
    same.len = 0;
    px.nsame = 0;
    for (CettaExprIndex g = 1; g < body->expr.len; g++) {
        const Atom *goal = body->expr.elems[g];
        const char *name = atom_name_cstr(goal->expr.elems[0]);
        size_t arity = (size_t)goal->expr.len - 1u;
        if (!has_operator(x->heads, name, arity) &&
            (has_operator(x->capabilities, name, arity) || find_capability(x->moded_caps, name, arity) != NULL)) {
            const GroundRelationV1 *gr = ground_relation(name, arity);
            if (gr) {
                for (size_t a = 0; a < arity; a++)
                    if (!term_ground(&vars, goal->expr.elems[a + 1u])) {
                        rulec_error(x->error, x->error_size,
                                    "rulec-direct: rule %s in mode %s asks the ground relation %s of an unbound argument",
                                    rule->source->name, mname, name);
                        goto done;
                    }
                if (!push_operator(x->queried, gr->name, gr->arity)) { rulec_error(x->error, x->error_size, "rulec-direct: out of memory"); goto done; }
                rb_puts(&prem, " (LCons (RelationQuery ");
                rb_wire_string(&prem, name, strlen(name));
                rb_puts(&prem, " ");
                px.out = &prem;
                if (!pattern_begin(&px, false)) goto done;
                for (size_t a = 0; a < arity; a++) {
                    rb_puts(&prem, "(LCons ");
                    if (!write_pattern(&px, goal->expr.elems[a + 1u], false)) goto done;
                    rb_puts(&prem, " ");
                }
                rb_puts(&prem, "LNil");
                for (size_t a = 0; a < arity; a++) rb_puts(&prem, ")");
                rb_puts(&prem, ")");
                nprem++;
                continue;
            }
            const DirectOperatorV1 *cap = find_capability(x->moded_caps, name, arity);
            if (!cap || !cap->modes || strlen(cap->modes) != arity) {
                rulec_error(x->error, x->error_size,
                            "rulec-direct: rule %s in mode %s asks the ground relation %s/%zu, which C has no realization of",
                            rule->source->name, mname, name, arity);
                goto done;
            }
            for (size_t a = 0; a < arity; a++)
                if (cap->modes[a] == '1' && !term_ground(&vars, goal->expr.elems[a + 1u])) {
                    rulec_error(x->error, x->error_size,
                                "rulec-direct: rule %s in mode %s asks the external capability %s of an unbound input %zu",
                                rule->source->name, mname, name, a + 1u);
                    goto done;
                }
            char *cname = str_printf("%s:%s", name, cap->modes);
            if (!cname) { rulec_error(x->error, x->error_size, "rulec-direct: out of memory"); goto done; }
            if (!ext_caps_add(x->ext_caps, x->names, name, arity, cap->modes, cname,
                              x->functions ? cap->function : NULL, x->error, x->error_size)) {
                free(cname);
                goto done;
            }
            rb_puts(&prem, " (LCons (Congruence ");
            write_app_open(&prem, cname);
            px.out = &prem;
            if (!pattern_begin(&px, false)) { free(cname); goto done; }
            size_t c2 = 0;
            for (size_t a = 0; a < arity; a++) {
                if (cap->modes[a] != '1') continue;
                rb_puts(&prem, "(LCons ");
                if (!write_pattern(&px, goal->expr.elems[a + 1u], false)) { free(cname); goto done; }
                rb_puts(&prem, " ");
                c2++;
            }
            rb_puts(&prem, "LNil");
            for (size_t i = 0; i < c2; i++) rb_puts(&prem, ")");
            rb_puts(&prem, ") ");
            if (!pattern_begin(&px, true)) { free(cname); goto done; }
            size_t outs = 0;
            for (size_t a = 0; a < arity; a++) outs += cap->modes[a] == '0';
            if (outs == 0u) rb_puts(&prem, "(PApp \"yes\" LNil)");
            else if (outs == 1u) {
                for (size_t a = 0; a < arity; a++)
                    if (cap->modes[a] == '0' && !write_pattern(&px, goal->expr.elems[a + 1u], true)) { free(cname); goto done; }
            } else {
                char tuple[512];
                snprintf(tuple, sizeof tuple, "%s answer", cname);
                write_app_open(&prem, tuple);
                size_t c3 = 0;
                for (size_t a = 0; a < arity; a++) {
                    if (cap->modes[a] != '0') continue;
                    rb_puts(&prem, "(LCons ");
                    if (!write_pattern(&px, goal->expr.elems[a + 1u], true)) { free(cname); goto done; }
                    rb_puts(&prem, " ");
                    c3++;
                }
                rb_puts(&prem, "LNil");
                for (size_t i = 0; i < c3; i++) rb_puts(&prem, ")");
                rb_puts(&prem, ")");
            }
            free(cname);
            rb_puts(&prem, ")");
            nprem++;
            rb_put(&prem, same.len ? (const char *)same.bytes : "", same.len);
            nprem += px.nsame;
            same.len = 0;
            px.nsame = 0;
            continue;
        }
        uint8_t *input = calloc(arity ? arity : 1u, 1u);
        if (!input) { rulec_error(x->error, x->error_size, "rulec-direct: out of memory"); goto done; }
        for (size_t a = 0; a < arity; a++) input[a] = term_ground(&vars, goal->expr.elems[a + 1u]);
        const DirectBindingModeV1 *cm = selected_mode(x->modes, name, arity, input);
        free(input);
        if (!cm) {
            rulec_error(x->error, x->error_size, "rulec-direct: rule %s in mode %s calls %s/%zu in a mode the analysis did not select",
                        rule->source->name, mname, name, arity);
            goto done;
        }
        char *cname = mode_name(cm);
        if (!cname) { rulec_error(x->error, x->error_size, "rulec-direct: out of memory"); goto done; }
        rb_puts(&prem, " (LCons (Congruence ");
        write_app_open(&prem, cname);
        px.out = &prem;
        if (!pattern_begin(&px, false)) { free(cname); goto done; }
        size_t c2 = 0;
        for (size_t a = 0; a < arity; a++) {
            if (!cm->input_ground[a]) continue;
            rb_puts(&prem, "(LCons ");
            if (!write_pattern(&px, goal->expr.elems[a + 1u], false)) { free(cname); goto done; }
            rb_puts(&prem, " ");
            c2++;
        }
        rb_puts(&prem, "LNil");
        for (size_t i = 0; i < c2; i++) rb_puts(&prem, ")");
        rb_puts(&prem, ") ");
        /* the target: the outputs bound by matching */
        if (!pattern_begin(&px, true)) { free(cname); goto done; }
        size_t outs = mode_outputs(cm);
        if (outs == 0u) rb_puts(&prem, "(PApp \"yes\" LNil)");
        else if (outs == 1u) {
            for (size_t a = 0; a < arity; a++)
                if (!cm->input_ground[a] && !write_pattern(&px, goal->expr.elems[a + 1u], true)) { free(cname); goto done; }
        } else {
            char tuple[512];
            snprintf(tuple, sizeof tuple, "%s answer", cname);
            write_app_open(&prem, tuple);
            size_t c3 = 0;
            for (size_t a = 0; a < arity; a++) {
                if (cm->input_ground[a]) continue;
                rb_puts(&prem, "(LCons ");
                if (!write_pattern(&px, goal->expr.elems[a + 1u], true)) { free(cname); goto done; }
                rb_puts(&prem, " ");
                c3++;
            }
            rb_puts(&prem, "LNil");
            for (size_t i = 0; i < c3; i++) rb_puts(&prem, ")");
            rb_puts(&prem, ")");
        }
        free(cname);
        rb_puts(&prem, ")");
        nprem++;
        rb_put(&prem, same.len ? (const char *)same.bytes : "", same.len);
        nprem += px.nsame;
        same.len = 0;
        px.nsame = 0;
    }
    /* the right side: the head's outputs */
    for (size_t a = 0; a < m->arity; a++)
        if (!m->input_ground[a] && !term_ground(&vars, head->expr.elems[a + 1u])) {
            rulec_error(x->error, x->error_size, "rulec-direct: rule %s in mode %s leaves its output %zu unbound",
                        rule->source->name, mname, a + 1u);
            goto done;
        }
    px.out = &rhs;
    if (!pattern_begin(&px, false)) goto done;
    size_t outs = mode_outputs(m);
    if (outs == 0u) rb_puts(&rhs, "(PApp \"yes\" LNil)");
    else if (outs == 1u) {
        for (size_t a = 0; a < m->arity; a++)
            if (!m->input_ground[a] && !write_pattern(&px, head->expr.elems[a + 1u], false)) goto done;
    } else {
        char tuple[512];
        snprintf(tuple, sizeof tuple, "%s answer", mname);
        write_app_open(&rhs, tuple);
        size_t c3 = 0;
        for (size_t a = 0; a < m->arity; a++) {
            if (m->input_ground[a]) continue;
            rb_puts(&rhs, "(LCons ");
            if (!write_pattern(&px, head->expr.elems[a + 1u], false)) goto done;
            rb_puts(&rhs, " ");
            c3++;
        }
        rb_puts(&rhs, "LNil");
        for (size_t i = 0; i < c3; i++) rb_puts(&rhs, ")");
        rb_puts(&rhs, ")");
    }
    /* the row: label, variables, premises, left side, right side */
    {
        bool unique = true;
        for (size_t o = 0; o < x->rules->len; o++)
            if (o != rule_index && x->rules->items[o].source && rule->source &&
                strcmp(x->rules->items[o].source->name, rule->source->name) == 0)
                unique = false;
        char *label = unique ? str_printf("%s:%s", rule->source->name, strchr(mname, ':') + 1)
                             : str_printf("%s#%zu:%s", rule->source->name, rule->source_index, strchr(mname, ':') + 1);
        if (!label) { rulec_error(x->error, x->error_size, "rulec-direct: out of memory"); goto done; }
        rb_puts(out, "(ScopedRewriteRuleV1 ");
        rb_wire_string(out, label, strlen(label));
        free(label);
        rb_puts(out, " ");
        for (size_t v = 0; v < vars.len; v++) {
            rb_puts(out, "(LCons (TypeBinding ");
            rb_wire_string(out, vars.name[v], strlen(vars.name[v]));
            rb_puts(out, " (TBase \"Term\")) ");
        }
        rb_puts(out, "LNil");
        for (size_t v = 0; v < vars.len; v++) rb_puts(out, ")");
        rb_puts(out, " ");
        if (prem.len) rb_put(out, (const char *)prem.bytes + 1, prem.len - 1u);
        rb_puts(out, prem.len ? " LNil" : "LNil");
        for (size_t i = 0; i < nprem; i++) rb_puts(out, ")");
        rb_puts(out, " ");
        rb_put(out, (const char *)lhs.bytes, lhs.len);
        rb_puts(out, " ");
        rb_put(out, (const char *)rhs.bytes, rhs.len);
        rb_puts(out, " RuleBindingNone)\n");
    }
    ok = !out->nomem && !lhs.nomem && !prem.nomem && !rhs.nomem && !same.nomem;
    if (!ok) rulec_error(x->error, x->error_size, "rulec-direct: out of memory");
    if (px.used_same) *x->used_same = true;
done:
    free(px.before);
    free(mname);
    free(lhs.bytes); free(prem.bytes); free(same.bytes); free(rhs.bytes);
    vars_free(&vars);
    return ok;
}

/* ---- MeTTa functions -------------------------------------------------------
 * A capability whose PeTTa realization applies a function to its inputs,
 * (let ?x (F ?a0 ..) (quote (NAME ?a0 .. ?x))), is compiled from F's
 * equations when the C target is given the MeTTa programs that define them
 * (cetta_gslt_render_rulec_v1's functions): the capability's judgment
 * NAME:BITS(inputs) ~> F(inputs), and each function the equations reach a
 * judgment F#N of its N arguments, its equations its rules.  The functions
 * are those of CeTTa's PeTTa lane: an equation's body is evaluated call by
 * value, innermost first and left to right; a call of a function no equation
 * of which matches has no value (the rule asking it fails).  Read as rules:
 *   - a call of a function, or of a grounded operation (rc_metta_ops.h: the
 *     atoms' structure, numbers, booleans, and lib/str, lib/float and
 *     lib/integer by name), is a premise; an expression of another head is
 *     data, its arguments evaluated; a boolean literal is the boolean value;
 *     the libraries str, float, integer and binary by name;
 *   - (if C T E) is a judgment of C's truth (and the variables T and E read)
 *     with a rule for true and one for false, which the judgment's dispatch
 *     tells apart (so a branch's last call is a tail call); (if (== A B) T E)
 *     asks the truth of A and B being the same atom;
 *   - (let P V B) binds P to V's value: a variable, a pattern (a premise's
 *     target, which fails when it does not match), a pattern of N elements
 *     whatever its head (read through (%tuple N)); a variable bound before is
 *     compared, as the PeTTa lane compares it;
 *   - (case V ((P1 B1) ...)) takes the first branch whose pattern matches:
 *     one judgment of V whose rules are exclusive, a rule per branch with
 *     its body's premises, each carrying the complement of the earlier
 *     patterns it overlaps (a test that the value has none of a constructor,
 *     ctor-different, or a refinement), so that rulec's decision DAG
 *     dispatches on V; a branch the complement splits into several rules
 *     has its body as a judgment; V an expression of K elements whose
 *     patterns all have K elements is matched column by column (see the
 *     case section below);
 *   - (empty) has no value; (quote X) is X as data; and, or and not are
 *     conditionals.
 * Anything else (a nondeterministic form, a space or a state) is refused
 * with the function that has it. */

static char **g_rulec_function_paths;
static size_t g_rulec_function_path_count;
static char **g_rulec_function_entries;   /* NAME#ARITY: functions the host calls by their judgments */
static size_t g_rulec_function_entry_count;
static char **g_rulec_host_namespaces;    /* NS: a call of an undefined function NS... is the host's block */
static size_t g_rulec_host_namespace_count;
static char **g_rulec_native_namespaces;  /* NS: a call of an undefined function NS... is CeTTa's native operation */
static size_t g_rulec_native_namespace_count;

void cetta_gslt_rulec_set_native_namespaces_v1(const char *const *namespaces, size_t count) {
    for (size_t i = 0; i < g_rulec_native_namespace_count; i++) free(g_rulec_native_namespaces[i]);
    free(g_rulec_native_namespaces);
    g_rulec_native_namespaces = NULL;
    g_rulec_native_namespace_count = 0;
    if (!count) return;
    g_rulec_native_namespaces = calloc(count, sizeof *g_rulec_native_namespaces);
    if (!g_rulec_native_namespaces) return;
    for (size_t i = 0; i < count; i++) g_rulec_native_namespaces[i] = str_printf("%s", namespaces[i]);
    g_rulec_native_namespace_count = count;
}

void cetta_gslt_rulec_set_host_namespaces_v1(const char *const *namespaces, size_t count) {
    for (size_t i = 0; i < g_rulec_host_namespace_count; i++) free(g_rulec_host_namespaces[i]);
    free(g_rulec_host_namespaces);
    g_rulec_host_namespaces = NULL;
    g_rulec_host_namespace_count = 0;
    if (!count) return;
    g_rulec_host_namespaces = calloc(count, sizeof *g_rulec_host_namespaces);
    if (!g_rulec_host_namespaces) return;
    for (size_t i = 0; i < count; i++) g_rulec_host_namespaces[i] = str_printf("%s", namespaces[i]);
    g_rulec_host_namespace_count = count;
}

void cetta_gslt_rulec_set_function_entries_v1(const char *const *entries, size_t count) {
    for (size_t i = 0; i < g_rulec_function_entry_count; i++) free(g_rulec_function_entries[i]);
    free(g_rulec_function_entries);
    g_rulec_function_entries = NULL;
    g_rulec_function_entry_count = 0;
    if (!count) return;
    g_rulec_function_entries = calloc(count, sizeof *g_rulec_function_entries);
    if (!g_rulec_function_entries) return;
    for (size_t i = 0; i < count; i++) g_rulec_function_entries[i] = str_printf("%s", entries[i]);
    g_rulec_function_entry_count = count;
}

void cetta_gslt_rulec_set_functions_v1(const char *const *paths, size_t count) {
    for (size_t i = 0; i < g_rulec_function_path_count; i++) free(g_rulec_function_paths[i]);
    free(g_rulec_function_paths);
    g_rulec_function_paths = NULL;
    g_rulec_function_path_count = 0;
    if (!count) return;
    g_rulec_function_paths = calloc(count, sizeof *g_rulec_function_paths);
    if (!g_rulec_function_paths) return;
    for (size_t i = 0; i < count; i++) g_rulec_function_paths[i] = str_printf("%s", paths[i]);
    g_rulec_function_path_count = count;
}

typedef struct {
    const char *name;
    size_t arity;
    const Atom **heads;
    const Atom **bodies;
    size_t n, cap;
    char *jname;
    bool queued;
    size_t file;   /* the program that defines it */
} FnDefV1;

typedef struct {
    char *judgment;
    const char *cfn;
    const char *why;
} FnBlockV1;

typedef struct {
    FnDefV1 *defs;
    size_t ndefs, capdefs;
    size_t *queue;
    size_t nqueue, capqueue, done;
    Atom **forms;
    size_t nforms;
    Arena arena;
    bool arena_ready;
    NamesV1 *names;
    RBufV1 rows;
    size_t nrules;
    size_t helpers;
    size_t fresh;
    size_t labels;
    bool used_same, used_ctor;
    FnBlockV1 *blocks;
    size_t nblocks, capblocks;
    const char *where;   /* the function being compiled, for refusals */
    size_t *counts;      /* the rules written of each judgment, by its place in the names */
    size_t ncounts;
    char *error;
    size_t error_size;
    /* the programs' effects: states (bind! &NAME (new-state INIT)), spaces (bind! &NAME
     * (new-space)), and facts (the top-level expressions that are no equation) */
    struct { const char *name; const Atom *init; } *states;
    size_t nstates, capstates;
    const char **space_names;
    size_t nspaces, capspaces;
    /* spaces a program imports a file into, (import! &NAME FILE): the file's facts their first atoms */
    struct { const char *name; Atom *facts; } *space_inits;
    size_t nspace_inits, capspace_inits;
    const Atom **facts;
    size_t nfacts, capfacts;
    size_t synth;        /* variables made for the forms read as functions */
    const Atom **pctors; /* the expressions the programs' patterns are made of (data constructors) */
    size_t npctors, cappctors;
} FnCV1;

enum { FC_ERR = -1, FC_FAIL = 0, FC_OK = 1 };

static int fc_refuse(FnCV1 *fc, const char *format, const char *what) {
    char buf[512];
    snprintf(buf, sizeof buf, format, what);
    rulec_error(fc->error, fc->error_size, "rulec-direct: the function %s: %s", fc->where ? fc->where : "?", buf);
    return FC_ERR;
}

static void fc_free(FnCV1 *fc) {
    for (size_t i = 0; i < fc->ndefs; i++) { free(fc->defs[i].heads); free(fc->defs[i].bodies); free(fc->defs[i].jname); }
    free(fc->defs);
    free(fc->queue);
    free(fc->forms);
    free(fc->rows.bytes);
    for (size_t i = 0; i < fc->nblocks; i++) free(fc->blocks[i].judgment);
    free(fc->blocks);
    free(fc->counts);
    free(fc->states);
    free(fc->space_names);
    free(fc->space_inits);
    free(fc->facts);
    free(fc->pctors);
    if (fc->arena_ready) arena_free(&fc->arena);
}

static bool fc_head_is(const Atom *e, const char *name, size_t len);
static bool fc_push_ptr(const void ***items, size_t *n, size_t *cap, const void *x) {
    if (*n == *cap) {
        size_t c = *cap ? 2u * *cap : 16u;
        const void **g = realloc((void *)*items, c * sizeof *g);
        if (!g) return false;
        *items = g;
        *cap = c;
    }
    (*items)[(*n)++] = x;
    return true;
}

static long fc_state(const FnCV1 *fc, const char *name) {
    for (size_t i = 0; i < fc->nstates; i++) if (!strcmp(fc->states[i].name, name)) return (long)i;
    return -1;
}

static bool fc_space(const FnCV1 *fc, const char *name) {
    for (size_t i = 0; i < fc->nspaces; i++) if (!strcmp(fc->space_names[i], name)) return true;
    return false;
}

/* the symbol-headed expressions inside a pattern P: constructors of data */
static bool fc_pattern_ctors(FnCV1 *fc, const Atom *p) {
    if (p->kind != ATOM_EXPR || p->expr.len == 0) return true;
    if (p->expr.elems[0]->kind == ATOM_SYMBOL && !cetta_gslt_source_variable_v1(p->expr.elems[0]) &&
        !fc_push_ptr((const void ***)&fc->pctors, &fc->npctors, &fc->cappctors, p))
        return false;
    for (CettaExprIndex i = 0; i < p->expr.len; i++) if (!fc_pattern_ctors(fc, p->expr.elems[i])) return false;
    return true;
}
/* the patterns of the case forms in a body */
static bool fc_case_pattern_ctors(FnCV1 *fc, const Atom *e) {
    if (e->kind != ATOM_EXPR || e->expr.len == 0) return true;
    if (fc_head_is(e, "case", 3u) && e->expr.elems[2]->kind == ATOM_EXPR) {
        const Atom *bs = e->expr.elems[2];
        for (CettaExprIndex i = 0; i < bs->expr.len; i++) {
            const Atom *b = bs->expr.elems[i];
            if (b->kind == ATOM_EXPR && b->expr.len == 2u && !fc_pattern_ctors(fc, b->expr.elems[0])) return false;
        }
    }
    for (CettaExprIndex i = 0; i < e->expr.len; i++) if (!fc_case_pattern_ctors(fc, e->expr.elems[i])) return false;
    return true;
}
/* whether NAME of ARITY arguments is a constructor some pattern of the programs is made of */
static bool fc_is_pattern_ctor(const FnCV1 *fc, const char *name, size_t arity) {
    for (size_t i = 0; i < fc->npctors; i++) {
        const Atom *p = fc->pctors[i];
        if ((size_t)p->expr.len == arity + 1u && !strcmp(atom_name_cstr((Atom *)p->expr.elems[0]), name)) return true;
    }
    return false;
}

/* a directive of a program: a state or a space it binds */
static bool fc_is_var(const Atom *a);
/* the facts of the file a program imports into its space NAME, (import! &NAME MODULE), MODULE a
 * file beside the program's PATH (MODULE.metta), are the space's first atoms */
static bool fc_space_import(FnCV1 *fc, const char *name, const Atom *module, const char *path) {
    if (module->kind != ATOM_SYMBOL) return true;
    const char *mod = atom_name_cstr((Atom *)module);
    const char *slash = strrchr(path, '/');
    char *file = str_printf("%.*s%s.metta", slash ? (int)(slash - path + 1) : 0, path, mod);
    if (!file) return false;
    Atom **atoms = NULL;
    int n = parse_metta_file(file, &fc->arena, &atoms);
    free(file);
    if (n < 0) return true;   /* a module no file holds: a library's, which the space reads nothing of */
    Atom **facts = arena_alloc(&fc->arena, (size_t)(n ? n : 1) * sizeof *facts);
    size_t nr = 0;
    for (int i = 0; i < n; i++) {
        const Atom *x = atoms[i];
        if (x->kind == ATOM_SYMBOL && strcmp(atom_name_cstr((Atom *)x), "!") == 0) { i++; continue; }
        if (x->kind == ATOM_EXPR && x->expr.len > 0 && x->expr.elems[0]->kind == ATOM_SYMBOL &&
            !fc_is_var(x->expr.elems[0]) && strcmp(atom_name_cstr(x->expr.elems[0]), "=") != 0 &&
            strcmp(atom_name_cstr(x->expr.elems[0]), ":") != 0)
            facts[nr++] = (Atom *)x;
    }
    if (fc->nspace_inits == fc->capspace_inits) {
        size_t cap = fc->capspace_inits ? 2u * fc->capspace_inits : 8u;
        void *g = realloc(fc->space_inits, cap * sizeof *fc->space_inits);
        if (!g) return false;
        fc->space_inits = g;
        fc->capspace_inits = cap;
    }
    fc->space_inits[fc->nspace_inits].name = name;
    fc->space_inits[fc->nspace_inits].facts = atom_expr(&fc->arena, facts, (CettaExprLen)nr);
    fc->nspace_inits++;
    return true;
}

static bool fc_directive(FnCV1 *fc, const Atom *x, const char *path) {
    if (fc_head_is(x, "import!", 3u) && x->expr.elems[1]->kind == ATOM_SYMBOL &&
        fc_space(fc, atom_name_cstr((Atom *)x->expr.elems[1])))
        return fc_space_import(fc, atom_name_cstr((Atom *)x->expr.elems[1]), x->expr.elems[2], path);
    if (!fc_head_is(x, "bind!", 3u) || x->expr.elems[1]->kind != ATOM_SYMBOL) return true;
    const char *name = atom_name_cstr((Atom *)x->expr.elems[1]);
    const Atom *v = x->expr.elems[2];
    if (fc_head_is(v, "new-state", 2u)) {
        if (fc_state(fc, name) >= 0) return true;
        if (fc->nstates == fc->capstates) {
            size_t cap = fc->capstates ? 2u * fc->capstates : 16u;
            void *g = realloc(fc->states, cap * sizeof *fc->states);
            if (!g) return false;
            fc->states = g;
            fc->capstates = cap;
        }
        fc->states[fc->nstates].name = name;
        fc->states[fc->nstates].init = v->expr.elems[1];
        fc->nstates++;
        return true;
    }
    if (fc_head_is(v, "new-space", 1u) && !fc_space(fc, name))
        return fc_push_ptr((const void ***)&fc->space_names, &fc->nspaces, &fc->capspaces, name);
    return true;
}

static FnDefV1 *fc_def(FnCV1 *fc, const char *name, size_t arity) {
    for (size_t i = 0; i < fc->ndefs; i++)
        if (fc->defs[i].arity == arity && strcmp(fc->defs[i].name, name) == 0) return &fc->defs[i];
    return NULL;
}

static bool fc_is_var(const Atom *a) { return cetta_gslt_source_variable_v1(a); }
static const char *fc_var_name(const Atom *a) { return cetta_gslt_source_variable_name_v1(a); }

static bool fc_head_is(const Atom *e, const char *name, size_t len) {
    return e->kind == ATOM_EXPR && e->expr.len == len && e->expr.elems[0]->kind == ATOM_SYMBOL &&
           strcmp(atom_name_cstr(e->expr.elems[0]), name) == 0;
}

/* a boolean literal of the PeTTa lane: true, false, True, False, or a grounded boolean */
static int fc_bool_literal(const Atom *a) {
    if (a->kind == ATOM_GROUNDED && a->ground.gkind == GV_BOOL) return a->ground.bval ? 1 : 0;
    if (a->kind != ATOM_SYMBOL) return -1;
    const char *n = atom_name_cstr((Atom *)a);
    if (!strcmp(n, "true") || !strcmp(n, "True")) return 1;
    if (!strcmp(n, "false") || !strcmp(n, "False")) return 0;
    return -1;
}

static bool fc_load(FnCV1 *fc) {
    arena_init(&fc->arena);
    fc->arena_ready = true;
    for (size_t p = 0; p < g_rulec_function_path_count; p++) {
        Atom **atoms = NULL;
        int n = parse_metta_file(g_rulec_function_paths[p], &fc->arena, &atoms);
        if (n < 0) return rulec_error(fc->error, fc->error_size, "rulec-direct: cannot read the functions of %s", g_rulec_function_paths[p]);
        for (int i = 0; i < n; i++) {
            const Atom *x = atoms[i];
            if (x->kind == ATOM_SYMBOL && strcmp(atom_name_cstr((Atom *)x), "!") == 0) {
                if (i + 1 < n && !fc_directive(fc, atoms[i + 1], g_rulec_function_paths[p]))
                    return rulec_error(fc->error, fc->error_size, "rulec-direct: out of memory");
                i++;
                continue;
            }
            if (!fc_head_is(x, "=", 3u)) {
                /* a fact: a top-level expression headed by a symbol, no type declaration */
                if (x->kind == ATOM_EXPR && x->expr.len > 0 && x->expr.elems[0]->kind == ATOM_SYMBOL &&
                    !fc_is_var(x->expr.elems[0]) && strcmp(atom_name_cstr(x->expr.elems[0]), ":") != 0 &&
                    !fc_push_ptr((const void ***)&fc->facts, &fc->nfacts, &fc->capfacts, x))
                    return rulec_error(fc->error, fc->error_size, "rulec-direct: out of memory");
                continue;
            }
            const Atom *head = x->expr.elems[1];
            if (head->kind != ATOM_EXPR || head->expr.len == 0 || head->expr.elems[0]->kind != ATOM_SYMBOL)
                return rulec_error(fc->error, fc->error_size, "rulec-direct: %s: an equation whose left side is no call", g_rulec_function_paths[p]);
            const char *name = atom_name_cstr(head->expr.elems[0]);
            size_t arity = (size_t)head->expr.len - 1u;
            if (strstr(name, "*/"))
                return rulec_error(fc->error, fc->error_size, "rulec-direct: %s: a function named %s (a C comment would end inside its name)",
                                   g_rulec_function_paths[p], name);
            FnDefV1 *d = fc_def(fc, name, arity);
            if (!d) {
                if (fc->ndefs == fc->capdefs) {
                    size_t cap = fc->capdefs ? 2u * fc->capdefs : 256u;
                    FnDefV1 *g = realloc(fc->defs, cap * sizeof *g);
                    if (!g) return rulec_error(fc->error, fc->error_size, "rulec-direct: out of memory");
                    fc->defs = g;
                    fc->capdefs = cap;
                }
                d = &fc->defs[fc->ndefs++];
                *d = (FnDefV1){.name = name, .arity = arity, .jname = str_printf("%s#%zu", name, arity), .file = p};
            } else if (d->file != p)
                /* the PeTTa lane would answer a call of it once per program */
                return rulec_error(fc->error, fc->error_size, "rulec-direct: %s/%zu is defined both in %s and in %s",
                                   name, arity, g_rulec_function_paths[d->file], g_rulec_function_paths[p]);
            if (d->n == d->cap) {
                size_t cap = d->cap ? 2u * d->cap : 4u;
                const Atom **h = realloc(d->heads, cap * sizeof *h), **b = h ? realloc(d->bodies, cap * sizeof *b) : NULL;
                if (h) d->heads = h;
                if (!h || !b) return rulec_error(fc->error, fc->error_size, "rulec-direct: out of memory");
                d->bodies = b;
                d->cap = cap;
            }
            d->heads[d->n] = head;
            d->bodies[d->n] = x->expr.elems[2];
            d->n++;
            for (CettaExprIndex k = 1; k < head->expr.len; k++)
                if (!fc_pattern_ctors(fc, head->expr.elems[k])) return rulec_error(fc->error, fc->error_size, "rulec-direct: out of memory");
            if (!fc_case_pattern_ctors(fc, x->expr.elems[2])) return rulec_error(fc->error, fc->error_size, "rulec-direct: out of memory");
        }
    }
    /* the states' initial values: the function metta:state-init of a state's name, which the first
     * read of a state no write has set asks (rc_metta_effects.h) */
    if (fc->nstates) {
        if (fc->ndefs == fc->capdefs) {
            size_t cap = fc->capdefs ? 2u * fc->capdefs : 256u;
            FnDefV1 *g = realloc(fc->defs, cap * sizeof *g);
            if (!g) return rulec_error(fc->error, fc->error_size, "rulec-direct: out of memory");
            fc->defs = g;
            fc->capdefs = cap;
        }
        FnDefV1 *d = &fc->defs[fc->ndefs++];
        *d = (FnDefV1){.name = "metta:state-init", .arity = 1, .jname = str_printf("metta:state-init#1"), .file = 0};
        d->heads = calloc(fc->nstates, sizeof *d->heads);
        d->bodies = calloc(fc->nstates, sizeof *d->bodies);
        if (!d->jname || !d->heads || !d->bodies) return rulec_error(fc->error, fc->error_size, "rulec-direct: out of memory");
        d->cap = fc->nstates;
        Atom *head_sym = atom_symbol(&fc->arena, "metta:state-init");
        for (size_t i = 0; i < fc->nstates; i++) {
            Atom *hd[2] = {head_sym, atom_symbol(&fc->arena, fc->states[i].name)};
            d->heads[d->n] = atom_expr(&fc->arena, hd, 2u);
            d->bodies[d->n] = fc->states[i].init;
            d->n++;
        }
    }
    /* the spaces' first atoms: the function metta:space-init of a space's name, which the space's
     * first use asks (rc_metta_effects.h): the atoms as data */
    if (fc->nspace_inits) {
        if (fc->ndefs == fc->capdefs) {
            size_t cap = fc->capdefs ? 2u * fc->capdefs : 256u;
            FnDefV1 *g = realloc(fc->defs, cap * sizeof *g);
            if (!g) return rulec_error(fc->error, fc->error_size, "rulec-direct: out of memory");
            fc->defs = g;
            fc->capdefs = cap;
        }
        FnDefV1 *d = &fc->defs[fc->ndefs++];
        *d = (FnDefV1){.name = "metta:space-init", .arity = 1, .jname = str_printf("metta:space-init#1"), .file = 0};
        d->heads = calloc(fc->nspace_inits, sizeof *d->heads);
        d->bodies = calloc(fc->nspace_inits, sizeof *d->bodies);
        if (!d->jname || !d->heads || !d->bodies) return rulec_error(fc->error, fc->error_size, "rulec-direct: out of memory");
        d->cap = fc->nspace_inits;
        Atom *head_sym = atom_symbol(&fc->arena, "metta:space-init");
        Atom *quote = atom_symbol(&fc->arena, "quote");
        for (size_t i = 0; i < fc->nspace_inits; i++) {
            Atom *hd[2] = {head_sym, atom_symbol(&fc->arena, fc->space_inits[i].name)};
            Atom *q[2] = {quote, fc->space_inits[i].facts};
            d->heads[d->n] = atom_expr(&fc->arena, hd, 2u);
            d->bodies[d->n] = atom_expr(&fc->arena, q, 2u);
            d->n++;
        }
    }
    return true;
}

/* ---- a rule being written ---- */

typedef struct {
    const char *metta;   /* a variable of the functions */
    char *pat;           /* its value: a pattern of the rule */
} FnEnvV1;

typedef struct {
    RBufV1 prem;
    size_t nprem;
    char **vars;
    size_t nvars, capvars;
    FnEnvV1 *env;
    size_t nenv, capenv;
} FnRuleV1;

static void fr_free(FnRuleV1 *r) {
    free(r->prem.bytes);
    for (size_t i = 0; i < r->nvars; i++) free(r->vars[i]);
    free(r->vars);
    for (size_t i = 0; i < r->nenv; i++) free(r->env[i].pat);
    free(r->env);
    *r = (FnRuleV1){0};
}

static bool fr_has_var(const FnRuleV1 *r, const char *name) {
    for (size_t i = 0; i < r->nvars; i++) if (!strcmp(r->vars[i], name)) return true;
    return false;
}

static bool fr_add_var(FnRuleV1 *r, const char *name) {
    if (fr_has_var(r, name)) return true;
    if (r->nvars == r->capvars) {
        size_t cap = r->capvars ? 2u * r->capvars : 16u;
        char **g = realloc(r->vars, cap * sizeof *g);
        if (!g) return false;
        r->vars = g;
        r->capvars = cap;
    }
    r->vars[r->nvars] = str_printf("%s", name);
    return r->vars[r->nvars++] != NULL;
}

static const char *fr_env(const FnRuleV1 *r, const char *metta) {
    for (size_t i = r->nenv; i-- > 0;) if (!strcmp(r->env[i].metta, metta)) return r->env[i].pat;
    return NULL;
}

static bool fr_bind(FnRuleV1 *r, const char *metta, const char *pat) {
    if (r->nenv == r->capenv) {
        size_t cap = r->capenv ? 2u * r->capenv : 16u;
        FnEnvV1 *g = realloc(r->env, cap * sizeof *g);
        if (!g) return false;
        r->env = g;
        r->capenv = cap;
    }
    r->env[r->nenv] = (FnEnvV1){metta, str_printf("%s", pat)};
    return r->env[r->nenv++].pat != NULL;
}

static char *fc_fresh(FnCV1 *fc, FnRuleV1 *r, const char *prefix) {
    char *name = str_printf("%%%s%zu", prefix, fc->fresh++);
    if (!name || !fr_add_var(r, name)) { free(name); return NULL; }
    return name;
}

static void fc_fvar(RBufV1 *b, const char *name) {
    rb_puts(b, "(FVar ");
    rb_wire_string(b, name, strlen(name));
    rb_puts(b, ")");
}

/* (PApp "C" (LCons a0 ... LNil)) */
static void fc_app(RBufV1 *b, const char *ctor, char *const *args, size_t n) {
    rb_puts(b, "(PApp ");
    rb_wire_string(b, ctor, strlen(ctor));
    rb_puts(b, " ");
    for (size_t i = 0; i < n; i++) { rb_puts(b, "(LCons "); rb_puts(b, args[i]); rb_puts(b, " "); }
    rb_puts(b, "LNil");
    for (size_t i = 0; i < n; i++) rb_puts(b, ")");
    rb_puts(b, ")");
}

static bool fc_declare(FnCV1 *fc, const char *name, int kind, size_t arity) {
    char *n = str_printf("%s", name);
    return n && names_add(fc->names, n, kind, "Term", arity, fc->error, fc->error_size);
}

/* a premise J(args) ~> t, t a fresh variable: its pattern into OUT */
static bool fc_call(FnCV1 *fc, FnRuleV1 *r, const char *jname, char *const *args, size_t n, RBufV1 *out) {
    char *t = fc_fresh(fc, r, "t");
    if (!t) return false;
    rb_puts(&r->prem, " (LCons (Congruence ");
    fc_app(&r->prem, jname, args, n);
    rb_puts(&r->prem, " ");
    fc_fvar(&r->prem, t);
    rb_puts(&r->prem, ")");
    r->nprem++;
    fc_fvar(out, t);
    free(t);
    return true;
}

/* a premise J(args) ~> TARGET, a pattern */
static void fc_call_into(FnRuleV1 *r, const char *jname, char *const *args, size_t n, const char *target) {
    rb_puts(&r->prem, " (LCons (Congruence ");
    fc_app(&r->prem, jname, args, n);
    rb_puts(&r->prem, " ");
    rb_puts(&r->prem, target);
    rb_puts(&r->prem, ")");
    r->nprem++;
}

static void fc_query(FnRuleV1 *r, const char *relation, const char *a, const char *b) {
    rb_puts(&r->prem, " (LCons (RelationQuery ");
    rb_wire_string(&r->prem, relation, strlen(relation));
    rb_puts(&r->prem, " (LCons ");
    rb_puts(&r->prem, a);
    rb_puts(&r->prem, " (LCons ");
    rb_puts(&r->prem, b);
    rb_puts(&r->prem, " LNil)))");
    r->nprem++;
}

/* a grounded operation: its judgment, declared once, a block of the binding table */
static bool fc_block(FnCV1 *fc, const char *jname, size_t arity, const char *cfn, const char *why) {
    for (size_t i = 0; i < fc->nblocks; i++) if (!strcmp(fc->blocks[i].judgment, jname)) return true;
    if (!fc_declare(fc, jname, NAME_JUDGMENT, arity)) return false;
    if (fc->nblocks == fc->capblocks) {
        size_t cap = fc->capblocks ? 2u * fc->capblocks : 32u;
        FnBlockV1 *g = realloc(fc->blocks, cap * sizeof *g);
        if (!g) return rulec_error(fc->error, fc->error_size, "rulec-direct: out of memory");
        fc->blocks = g;
        fc->capblocks = cap;
    }
    fc->blocks[fc->nblocks++] = (FnBlockV1){str_printf("%s", jname), cfn, why};
    return true;
}

/* the rules written so far of the judgment JNAME */
static size_t fc_rules_of(const FnCV1 *fc, const char *jname) {
    long at = names_find(fc->names, jname);
    return at >= 0 && (size_t)at < fc->ncounts ? fc->counts[at] : 0u;
}

static void fc_count(FnCV1 *fc, const char *jname) {
    long at = names_find(fc->names, jname);
    if (at < 0) return;
    if ((size_t)at >= fc->ncounts) {
        size_t n = fc->names->cap > (size_t)at ? fc->names->cap : (size_t)at + 1u;
        size_t *g = realloc(fc->counts, n * sizeof *g);
        if (!g) return;
        memset(g + fc->ncounts, 0, (n - fc->ncounts) * sizeof *g);
        fc->counts = g;
        fc->ncounts = n;
    }
    fc->counts[at]++;
}

static void fc_rule(FnCV1 *fc, FnRuleV1 *r, const char *jname, const char *lhs, const char *rhs) {
    fc_count(fc, jname);
    RBufV1 *o = &fc->rows;
    char *label = str_printf("fn:%s#%zu", jname, fc->labels++);
    rb_puts(o, "(ScopedRewriteRuleV1 ");
    rb_wire_string(o, label ? label : "fn", label ? strlen(label) : 2u);
    free(label);
    rb_puts(o, " ");
    for (size_t v = 0; v < r->nvars; v++) {
        rb_puts(o, "(LCons (TypeBinding ");
        rb_wire_string(o, r->vars[v], strlen(r->vars[v]));
        rb_puts(o, " (TBase \"Term\")) ");
    }
    rb_puts(o, "LNil");
    for (size_t v = 0; v < r->nvars; v++) rb_puts(o, ")");
    rb_puts(o, " ");
    if (r->prem.len) rb_put(o, (const char *)r->prem.bytes + 1, r->prem.len - 1u);
    rb_puts(o, r->prem.len ? " LNil" : "LNil");
    for (size_t i = 0; i < r->nprem; i++) rb_puts(o, ")");
    rb_puts(o, " ");
    rb_puts(o, lhs);
    rb_puts(o, " ");
    rb_puts(o, rhs);
    rb_puts(o, " RuleBindingNone)\n");
    fc->nrules++;
}

/* ---- the variables an expression reads ---- */

typedef struct { const char **items; size_t n, cap; } FnNamesV1;

static bool fn_names_has(const FnNamesV1 *s, const char *x) {
    for (size_t i = 0; i < s->n; i++) if (!strcmp(s->items[i], x)) return true;
    return false;
}

static bool fn_names_add(FnNamesV1 *s, const char *x) {
    if (fn_names_has(s, x)) return true;
    if (s->n == s->cap) {
        size_t cap = s->cap ? 2u * s->cap : 16u;
        const char **g = realloc(s->items, cap * sizeof *g);
        if (!g) return false;
        s->items = g;
        s->cap = cap;
    }
    s->items[s->n++] = x;
    return true;
}

static bool fc_vars_of(const Atom *e, FnNamesV1 *out) {
    if (fc_is_var(e)) return fn_names_add(out, fc_var_name(e));
    if (e->kind == ATOM_EXPR)
        for (CettaExprIndex i = 0; i < e->expr.len; i++)
            if (!fc_vars_of(e->expr.elems[i], out)) return false;
    return true;
}

/* the variables of E bound in R, in their order there */
static bool fc_env_of(const FnRuleV1 *r, const Atom *const *es, size_t n, FnNamesV1 *out) {
    FnNamesV1 all = {0};
    bool ok = true;
    for (size_t i = 0; i < n && ok; i++) ok = fc_vars_of(es[i], &all);
    for (size_t i = 0; i < r->nenv && ok; i++)
        if (fn_names_has(&all, r->env[i].metta)) ok = fn_names_add(out, r->env[i].metta);
    free(all.items);
    return ok;
}

/* ---- expressions ---- */

static int fc_expr(FnCV1 *fc, FnRuleV1 *r, const Atom *e, RBufV1 *out);

static const struct { const char *metta; size_t arity; const char *cfn; } fc_ops[] = {
    {"cons-atom", 2, "rc_metta_cons_atom"}, {"decons-atom", 1, "rc_metta_decons_atom"},
    {"car-atom", 1, "rc_metta_car_atom"}, {"cdr-atom", 1, "rc_metta_cdr_atom"},
    {"size-atom", 1, "rc_metta_size_atom"}, {"index-atom", 2, "rc_metta_index_atom"},
    {"get-metatype", 1, "rc_metta_get_metatype"}, {"get-type", 1, "rc_metta_get_type"},
    {"is-member", 2, "rc_metta_is_member"}, {"union-atom", 2, "rc_metta_union_atom"},
    {"list:take", 2, "rc_metta_list_take"}, {"list:drop", 2, "rc_metta_list_drop"},
    {"list:reverse", 1, "rc_metta_list_reverse"},
    {"+", 2, "rc_metta_add"}, {"-", 2, "rc_metta_sub"}, {"*", 2, "rc_metta_mul"},
    {"<", 2, "rc_metta_less"}, {"<=", 2, "rc_metta_less_equal"},
    {">", 2, "rc_metta_greater"}, {">=", 2, "rc_metta_greater_equal"},
};

/* the judgment of a grounded operation (declared), or NULL */
static const char *fc_op(FnCV1 *fc, const char *name, size_t arity, bool *bad) {
    static char jname[96];
    for (size_t i = 0; i < sizeof fc_ops / sizeof *fc_ops; i++) {
        if (strcmp(fc_ops[i].metta, name) || fc_ops[i].arity != arity) continue;
        snprintf(jname, sizeof jname, "metta:%s#%zu", name, arity);
        if (!fc_block(fc, jname, arity, fc_ops[i].cfn, "a grounded operation of the PeTTa lane (rc_metta_ops.h)")) *bad = true;
        return jname;
    }
    return NULL;
}

/* str:NAME float:NAME integer:NAME: the library's judgment of the operation's name and its arguments */
static const char *fc_library(FnCV1 *fc, const char *name, size_t arity, const char **op, bool *bad) {
    static const char *const libs[4] = {"str:", "float:", "integer:", "binary:"};
    static const char *const cfns[4][4] = {
        {"rc_metta_str_0", "rc_metta_str_1", "rc_metta_str_2", "rc_metta_str_3"},
        {"rc_metta_float_0", "rc_metta_float_1", "rc_metta_float_2", "rc_metta_float_3"},
        {"rc_metta_integer_0", "rc_metta_integer_1", "rc_metta_integer_2", "rc_metta_integer_3"},
        {"rc_metta_binary_0", "rc_metta_binary_1", "rc_metta_binary_2", "rc_metta_binary_3"}};
    static char jname[64];
    for (int l = 0; l < 4; l++) {
        size_t n = strlen(libs[l]);
        if (strncmp(name, libs[l], n) || !name[n]) continue;
        if (arity > 3u) { *bad = true; fc_refuse(fc, "%s takes more arguments than a library operation does", name); return NULL; }
        *op = name + n;
        snprintf(jname, sizeof jname, "metta:%.*s#%zu", (int)(n - 1u), libs[l], arity + 1u);
        if (!fc_block(fc, jname, arity + 1u, cfns[l][arity],
                      "an operation of lib/str, lib/float, lib/integer or lib/binary by its name (rc_metta_ops.h)"))
            *bad = true;
        return jname;
    }
    return NULL;
}

/* a nullary operation's value: metta:true, metta:false */
static bool fc_constant(FnCV1 *fc, FnRuleV1 *r, const char *jname, const char *cfn, RBufV1 *out) {
    if (!fc_block(fc, jname, 0, cfn, "a boolean of the PeTTa lane (rc_metta_ops.h)")) return false;
    return fc_call(fc, r, jname, NULL, 0, out);
}

/* the expressions ES, each evaluated, into ARGS (owned) */
static int fc_args(FnCV1 *fc, FnRuleV1 *r, const Atom *const *es, size_t n, char **args) {
    for (size_t i = 0; i < n; i++) {
        RBufV1 b = {0};
        int s = fc_expr(fc, r, es[i], &b);
        if (s != FC_OK) {
            free(b.bytes);
            for (size_t j = 0; j < i; j++) free(args[j]);
            return s;
        }
        args[i] = b.bytes ? (char *)b.bytes : str_printf("%s", "");
    }
    return FC_OK;
}

static void fc_free_args(char **args, size_t n) { for (size_t i = 0; i < n; i++) free(args[i]); }

/* the expression of the values ARGS whose head is not a symbol: (metta:expr/N) up to six elements,
 * cons-atom onto the last six beyond that; a long one (more than 24) in parts of six, joined by
 * union-atom two by two (a premise for each part and each join, not for each element) */
static bool fc_build_expr(FnCV1 *fc, FnRuleV1 *r, char *const *args, size_t n, RBufV1 *out) {
    static const char *const cfns[7] = {NULL, "rc_metta_expr_1", "rc_metta_expr_2", "rc_metta_expr_3",
                                        "rc_metta_expr_4", "rc_metta_expr_5", "rc_metta_expr_6"};
    if (n > 24u) {
        size_t nparts = (n + 5u) / 6u;
        char **parts = calloc(nparts, sizeof *parts);
        if (!parts) return false;
        bool ok = true;
        for (size_t p = 0; p < nparts && ok; p++) {
            size_t at = p * 6u, k = n - at < 6u ? n - at : 6u;
            char jn[48];
            snprintf(jn, sizeof jn, "metta:expr#%zu", k);
            RBufV1 b = {0};
            ok = fc_block(fc, jn, k, cfns[k], "an expression whose head is not a symbol (rc_metta_ops.h)") &&
                 fc_call(fc, r, jn, args + at, k, &b);
            parts[p] = (char *)b.bytes;
        }
        while (ok && nparts > 1u) {
            size_t m = 0;
            for (size_t p = 0; p < nparts && ok; p += 2u) {
                if (p + 1u == nparts) { parts[m++] = parts[p]; continue; }
                char *pair[2] = {parts[p], parts[p + 1u]};
                RBufV1 b = {0};
                ok = fc_block(fc, "metta:union-atom#2", 2, "rc_metta_union_atom", "a grounded operation of the PeTTa lane (rc_metta_ops.h)") &&
                     fc_call(fc, r, "metta:union-atom#2", pair, 2, &b);
                free(parts[p]);
                free(parts[p + 1u]);
                parts[m++] = (char *)b.bytes;
            }
            nparts = m;
        }
        if (ok) rb_puts(out, parts[0]);
        for (size_t p = 0; p < nparts; p++) free(parts[p]);
        free(parts);
        return ok;
    }
    size_t tail = n > 6u ? 6u : n;
    char jn[48];
    snprintf(jn, sizeof jn, "metta:expr#%zu", tail);
    RBufV1 acc = {0};
    if (!fc_block(fc, jn, tail, cfns[tail], "an expression whose head is not a symbol (rc_metta_ops.h)") ||
        !fc_call(fc, r, jn, args + (n - tail), tail, &acc))
        return false;
    for (size_t i = n - tail; i-- > 0;) {
        char *pair[2] = {args[i], (char *)acc.bytes};
        RBufV1 next = {0};
        if (!fc_block(fc, "metta:cons-atom#2", 2, "rc_metta_cons_atom", "a grounded operation of the PeTTa lane (rc_metta_ops.h)") ||
            !fc_call(fc, r, "metta:cons-atom#2", pair, 2, &next)) { free(acc.bytes); return false; }
        free(acc.bytes);
        acc = next;
    }
    rb_puts(out, (char *)acc.bytes);
    free(acc.bytes);
    return true;
}

/* X as data: variables read, expressions built, nothing evaluated */
static int fc_data(FnCV1 *fc, FnRuleV1 *r, const Atom *x, RBufV1 *out) {
    if (fc_is_var(x)) {
        const char *p = fr_env(r, fc_var_name(x));
        if (!p) return fc_refuse(fc, "it reads the variable %s, which nothing binds", fc_var_name(x));
        rb_puts(out, p);
        return FC_OK;
    }
    int bv = fc_bool_literal(x);
    if (bv >= 0) return fc_constant(fc, r, bv ? "metta:true#0" : "metta:false#0", bv ? "rc_metta_true" : "rc_metta_false", out) ? FC_OK : FC_ERR;
    if (x->kind == ATOM_GROUNDED && x->ground.gkind == GV_FLOAT) {
        char text[64];
        snprintf(text, sizeof text, "\"%.17g\"", x->ground.fval);
        if (!fc_declare(fc, text, NAME_STRING, 0)) return FC_ERR;
        RBufV1 lit = {0};
        fc_app(&lit, text, NULL, 0);
        char *args[1] = {(char *)lit.bytes};
        bool ok = fc_block(fc, "metta:float#1", 1, "rc_metta_float_literal", "a float literal of the functions (rc_metta_ops.h)") &&
                  fc_call(fc, r, "metta:float#1", args, 1, out);
        free(lit.bytes);
        return ok ? FC_OK : FC_ERR;
    }
    if (x->kind == ATOM_GROUNDED && x->ground.gkind == GV_BIGINT) {
        /* an integer beyond the machine's words: from its decimal text */
        char *text = str_printf("\"%s\"", atom_bigint_cstr(x));
        if (!text || !fc_declare(fc, text, NAME_STRING, 0)) { free(text); return FC_ERR; }
        RBufV1 lit = {0};
        fc_app(&lit, text, NULL, 0);
        free(text);
        char *args[1] = {(char *)lit.bytes};
        bool ok = fc_block(fc, "metta:integer#1", 1, "rc_metta_integer_literal", "an integer literal beyond 64 bits (rc_metta_ops.h)") &&
                  fc_call(fc, r, "metta:integer#1", args, 1, out);
        free(lit.bytes);
        return ok ? FC_OK : FC_ERR;
    }
    if (x->kind == ATOM_EXPR && x->expr.len == 0) {
        rb_puts(out, "(PApp \"()\" LNil)");
        return FC_OK;
    }
    if (x->kind == ATOM_EXPR && (x->expr.elems[0]->kind != ATOM_SYMBOL || fc_is_var(x->expr.elems[0]))) {
        size_t n = (size_t)x->expr.len;
        char **args = calloc(n, sizeof *args);
        if (!args) return FC_ERR;
        int s = FC_OK;
        for (size_t i = 0; i < n && s == FC_OK; i++) {
            RBufV1 b = {0};
            s = fc_data(fc, r, x->expr.elems[i], &b);
            args[i] = (char *)b.bytes;
            if (s != FC_OK) { free(b.bytes); args[i] = NULL; }
        }
        if (s == FC_OK && !fc_build_expr(fc, r, args, n, out)) s = FC_ERR;
        fc_free_args(args, n);
        free(args);
        return s;
    }
    if (x->kind == ATOM_EXPR) {
        size_t n = (size_t)x->expr.len - 1u;
        char *ctor = str_printf("(%s %zu)", atom_name_cstr(x->expr.elems[0]), n);
        if (!ctor || !fc_declare(fc, ctor, NAME_EXPRESSION, n)) { free(ctor); return FC_ERR; }
        char **args = calloc(n ? n : 1u, sizeof *args);
        int s = args ? FC_OK : FC_ERR;
        for (size_t i = 0; i < n && s == FC_OK; i++) {
            RBufV1 b = {0};
            s = fc_data(fc, r, x->expr.elems[i + 1u], &b);
            args[i] = (char *)b.bytes;
            if (s != FC_OK) { free(b.bytes); args[i] = NULL; }
        }
        if (s == FC_OK) fc_app(out, ctor, args, n);
        if (args) { fc_free_args(args, n); free(args); }
        free(ctor);
        return s;
    }
    int kind;
    size_t arity;
    char *name = atom_ctor_name(x, &kind, &arity, fc->error, fc->error_size);
    if (!name) return FC_ERR;
    if (!fc_declare(fc, name, kind, 0)) { free(name); return FC_ERR; }
    fc_app(out, name, NULL, 0);
    free(name);
    return FC_OK;
}

/* ---- conditionals ---- */

/* a new judgment's name */
static char *fc_helper(FnCV1 *fc, const char *kind, size_t arity) {
    char *jname = str_printf("%s/%s#%zu", fc->where ? fc->where : "fn", kind, fc->helpers++);
    if (!jname || !fc_declare(fc, jname, NAME_JUDGMENT, arity)) { free(jname); return NULL; }
    return jname;
}

/* the left side J(FIRST.., the variables of PARAMS) of a helper */
static void fc_helper_lhs(RBufV1 *b, const char *jname, char *const *first, size_t nfirst, const FnNamesV1 *params) {
    size_t n = nfirst + params->n;
    char **args = calloc(n ? n : 1u, sizeof *args);
    for (size_t i = 0; i < nfirst; i++) args[i] = str_printf("%s", first[i]);
    for (size_t i = 0; i < params->n; i++) {
        RBufV1 v = {0};
        fc_fvar(&v, params->items[i]);
        args[nfirst + i] = (char *)v.bytes;
    }
    fc_app(b, jname, args, n);
    fc_free_args(args, n);
    free(args);
}

/* one rule of a helper: J(FIRST.., PARAMS..) ~> BODY, PARAMS bound to the variables of the
 * functions of the same names */
static int fc_helper_rule(FnCV1 *fc, const char *jname, char *const *first, size_t nfirst,
                          const FnNamesV1 *params, const Atom *body) {
    FnRuleV1 r = {0};
    for (size_t i = 0; i < params->n; i++) {
        RBufV1 v = {0};
        fc_fvar(&v, params->items[i]);
        bool ok = fr_add_var(&r, params->items[i]) && fr_bind(&r, params->items[i], (char *)v.bytes);
        free(v.bytes);
        if (!ok) { fr_free(&r); return FC_ERR; }
    }
    RBufV1 lhs = {0}, rhs = {0};
    fc_helper_lhs(&lhs, jname, first, nfirst, params);
    int s = fc_expr(fc, &r, body, &rhs);
    if (s == FC_OK) fc_rule(fc, &r, jname, (char *)lhs.bytes, (char *)rhs.bytes);
    free(lhs.bytes);
    free(rhs.bytes);
    fr_free(&r);
    return s == FC_ERR ? FC_ERR : FC_OK;
}

static bool fc_is_empty(const Atom *e) { return fc_head_is(e, "empty", 1u); }

/* the call of a helper J(FIRST.., the values of PARAMS in R) ~> its value */
static bool fc_helper_call(FnCV1 *fc, FnRuleV1 *r, const char *jname, char *const *first, size_t nfirst,
                           const FnNamesV1 *params, RBufV1 *out) {
    size_t n = nfirst + params->n;
    char **args = calloc(n ? n : 1u, sizeof *args);
    if (!args) return false;
    for (size_t i = 0; i < nfirst; i++) args[i] = str_printf("%s", first[i]);
    for (size_t i = 0; i < params->n; i++) args[nfirst + i] = str_printf("%s", fr_env(r, params->items[i]));
    bool ok = fc_call(fc, r, jname, args, n, out);
    fc_free_args(args, n);
    free(args);
    return ok;
}

/* a literal that the dispatch of a judgment reads as a constructor (rulec's atoms view): a string, an
 * integer, a symbol (no variable, no boolean) or the empty expression () */
static bool fc_dispatch_literal(const Atom *x) {
    if (fc_is_var(x) || fc_bool_literal(x) >= 0) return false;
    if (x->kind == ATOM_GROUNDED) return x->ground.gkind == GV_INT || x->ground.gkind == GV_STRING;
    if (x->kind == ATOM_EXPR) return x->expr.len == 0;
    return x->kind == ATOM_SYMBOL;
}

/* the second rule of a literal's dispatch: J(V, PARAMS..) ~> BODY for a value V of none of the
 * literal's constructor (its skeleton SKEL) */
static int fc_helper_rule_other(FnCV1 *fc, const char *jname, const char *skel, const FnNamesV1 *params, const Atom *body) {
    FnRuleV1 r = {0};
    char *v = fc_fresh(fc, &r, "v");
    if (!v) return FC_ERR;
    for (size_t i = 0; i < params->n; i++) {
        RBufV1 pv = {0};
        fc_fvar(&pv, params->items[i]);
        bool ok = fr_add_var(&r, params->items[i]) && fr_bind(&r, params->items[i], (char *)pv.bytes);
        free(pv.bytes);
        if (!ok) { free(v); fr_free(&r); return FC_ERR; }
    }
    RBufV1 vv = {0};
    fc_fvar(&vv, v);
    free(v);
    fc_query(&r, "%ctor-different", (char *)vv.bytes, skel);
    fc->used_ctor = true;
    char *first[1] = {(char *)vv.bytes};
    RBufV1 lhs = {0}, rhs = {0};
    fc_helper_lhs(&lhs, jname, first, 1, params);
    int s = fc_expr(fc, &r, body, &rhs);
    if (s == FC_OK) fc_rule(fc, &r, jname, (char *)lhs.bytes, (char *)rhs.bytes);
    free(vv.bytes);
    free(lhs.bytes);
    free(rhs.bytes);
    fr_free(&r);
    return s == FC_ERR ? FC_ERR : FC_OK;
}

/* (if (== X LIT) T E), LIT a literal the dispatch reads: a judgment of X's value, a rule for LIT and
 * one for any other value (ctor-different), as a case on X would be; no comparison is called */
static int fc_if_literal(FnCV1 *fc, FnRuleV1 *r, const Atom *x, const Atom *lit, const Atom *then_e, const Atom *else_e,
                         const FnNamesV1 *params, RBufV1 *out) {
    RBufV1 vb = {0}, lp = {0};
    int s = fc_expr(fc, r, x, &vb);
    if (s == FC_OK) s = fc_data(fc, r, lit, &lp);
    char *jname = s == FC_OK ? fc_helper(fc, "if", 1u + params->n) : NULL;
    if (s == FC_OK && !jname) s = FC_ERR;
    char *t_first[1] = {(char *)lp.bytes};
    if (s == FC_OK && !fc_is_empty(then_e)) s = fc_helper_rule(fc, jname, t_first, 1, params, then_e);
    if (s == FC_OK && !fc_is_empty(else_e)) s = fc_helper_rule_other(fc, jname, (char *)lp.bytes, params, else_e);
    char *call_first[1] = {(char *)vb.bytes};
    bool live = s == FC_OK && fc_rules_of(fc, jname) > 0;
    if (live && !fc_helper_call(fc, r, jname, call_first, 1, params, out)) s = FC_ERR;
    if (s == FC_OK && !live) s = FC_FAIL;
    free(jname);
    free(vb.bytes);
    free(lp.bytes);
    return s;
}

static int fc_if(FnCV1 *fc, FnRuleV1 *r, const Atom *cond, const Atom *then_e, const Atom *else_e, RBufV1 *out) {
    for (;;) {
        bool neg = fc_head_is(cond, "not", 2u), ne = fc_head_is(cond, "!=", 3u);
        if (!neg && !ne) break;
        const Atom *t = then_e;
        then_e = else_e;
        else_e = t;
        if (neg) cond = cond->expr.elems[1];
        else {
            Atom *eq[3] = {atom_symbol(&fc->arena, "=="), cond->expr.elems[1], cond->expr.elems[2]};
            cond = atom_expr(&fc->arena, eq, 3u);
        }
    }
    const Atom *branches[2] = {then_e, else_e};
    FnNamesV1 params = {0};
    if (!fc_env_of(r, branches, 2, &params)) return FC_ERR;
    if (fc_head_is(cond, "==", 3u)) {
        const Atom *a = cond->expr.elems[1], *b = cond->expr.elems[2];
        const Atom *lit = fc_dispatch_literal(b) ? b : fc_dispatch_literal(a) ? a : NULL;
        if (lit) {
            int ls = fc_if_literal(fc, r, lit == b ? a : b, lit, then_e, else_e, &params, out);
            free(params.items);
            return ls;
        }
    }
    /* the condition's truth, %true or %false: (== A B) asked as one operation */
    RBufV1 truth = {0};
    int s = FC_OK;
    if (!(fc_declare(fc, "%true", NAME_SYMBOL, 0) && fc_declare(fc, "%false", NAME_SYMBOL, 0))) s = FC_ERR;
    if (s == FC_OK && fc_head_is(cond, "==", 3u)) {
        char *ab[2] = {NULL, NULL};
        s = fc_args(fc, r, (const Atom *const *)&cond->expr.elems[1], 2, ab);
        if (s == FC_OK && !(fc_block(fc, "metta:same-truth#2", 2, "rc_metta_same_truth", "whether two atoms are the same, as a truth (rc_metta_ops.h)") &&
                            fc_call(fc, r, "metta:same-truth#2", ab, 2, &truth)))
            s = FC_ERR;
        if (s == FC_OK) fc_free_args(ab, 2);
    } else if (s == FC_OK) {
        RBufV1 cb = {0};
        s = fc_expr(fc, r, cond, &cb);
        char *cargs[1] = {(char *)cb.bytes};
        if (s == FC_OK && !(fc_block(fc, "metta:truth#1", 1, "rc_metta_truth", "a boolean's truth (rc_metta_ops.h)") &&
                            fc_call(fc, r, "metta:truth#1", cargs, 1, &truth)))
            s = FC_ERR;
        free(cb.bytes);
    }
    if (s != FC_OK) { free(truth.bytes); free(params.items); return s; }
    char *jname = fc_helper(fc, "if", 1u + params.n);
    if (!jname) s = FC_ERR;
    char *t_first[1] = {"(PApp \"%true\" LNil)"}, *f_first[1] = {"(PApp \"%false\" LNil)"};
    if (s == FC_OK && !fc_is_empty(then_e)) s = fc_helper_rule(fc, jname, t_first, 1, &params, then_e);
    if (s == FC_OK && !fc_is_empty(else_e)) s = fc_helper_rule(fc, jname, f_first, 1, &params, else_e);
    char *call_first[1] = {(char *)truth.bytes};
    bool live = s == FC_OK && fc_rules_of(fc, jname) > 0;
    if (live && !fc_helper_call(fc, r, jname, call_first, 1, &params, out)) s = FC_ERR;
    if (s == FC_OK && !live) s = FC_FAIL;
    free(jname);
    free(truth.bytes);
    free(params.items);
    return s;
}

/* ---- patterns ---- */

/* whether P is a pattern rulec reads: variables, literals and expressions headed by a symbol */
static bool fc_native_pattern(const Atom *p) {
    if (fc_is_var(p)) return true;
    if (fc_bool_literal(p) >= 0) return false;
    if (p->kind == ATOM_GROUNDED) return p->ground.gkind == GV_INT || p->ground.gkind == GV_STRING;
    if (p->kind == ATOM_SYMBOL) return true;
    if (p->kind == ATOM_EXPR && p->expr.len == 0) return true;   /* the empty expression's literal () */
    if (p->kind != ATOM_EXPR || p->expr.elems[0]->kind != ATOM_SYMBOL || fc_is_var(p->expr.elems[0]))
        return false;
    for (CettaExprIndex i = 1; i < p->expr.len; i++) if (!fc_native_pattern(p->expr.elems[i])) return false;
    return true;
}

/* P written as a binding pattern of R: a variable bound before is its value (rulec compares it), a new
 * one becomes bound under its own name; NEW collects the new ones */
static bool g_fc_lhs;   /* writing a left side: a variable met again there is a fresh one compared */

static int fc_bind_pattern(FnCV1 *fc, FnRuleV1 *r, const Atom *p, RBufV1 *out, FnNamesV1 *newvars) {
    if (fc_is_var(p)) {
        const char *name = fc_var_name(p);
        const char *bound = fr_env(r, name);
        if (bound && fn_names_has(newvars, name)) {
            if (!g_fc_lhs) return fc_refuse(fc, "a pattern binds the variable %s twice", name);
            char *f = fc_fresh(fc, r, "same");
            if (!f) return FC_ERR;
            RBufV1 fv = {0};
            fc_fvar(&fv, f);
            fc->used_same = true;
            fc_query(r, SAME_RELATION, bound, (char *)fv.bytes);
            rb_puts(out, (char *)fv.bytes);
            free(fv.bytes);
            free(f);
            return FC_OK;
        }
        if (bound) { rb_puts(out, bound); return FC_OK; }
        RBufV1 v = {0};
        fc_fvar(&v, name);
        bool ok = fr_add_var(r, name) && fr_bind(r, name, (char *)v.bytes) && fn_names_add(newvars, name);
        rb_puts(out, (char *)v.bytes);
        free(v.bytes);
        return ok ? FC_OK : FC_ERR;
    }
    if (!fc_native_pattern(p)) return fc_refuse(fc, "%s", "a pattern of an expression whose head is not a symbol, inside another pattern");
    int kind;
    size_t arity;
    char *name = atom_ctor_name(p, &kind, &arity, fc->error, fc->error_size);
    if (!name || !fc_declare(fc, name, kind, arity)) { free(name); return FC_ERR; }
    char **args = calloc(arity ? arity : 1u, sizeof *args);
    int s = args ? FC_OK : FC_ERR;
    for (size_t i = 0; i < arity && s == FC_OK; i++) {
        RBufV1 b = {0};
        s = fc_bind_pattern(fc, r, p->expr.elems[i + 1u], &b, newvars);
        args[i] = (char *)b.bytes;
        if (s != FC_OK) { free(b.bytes); args[i] = NULL; }
    }
    if (s == FC_OK) fc_app(out, name, args, arity);
    if (args) { fc_free_args(args, arity); free(args); }
    free(name);
    return s;
}

/* P matched against the value VAL in R (a premise); P of N elements whatever its head through
 * (%tuple N) */
static int fc_match(FnCV1 *fc, FnRuleV1 *r, const Atom *p, const char *val) {
    FnNamesV1 newvars = {0};
    if (fc_is_var(p)) {
        const char *name = fc_var_name(p);
        const char *bound = fr_env(r, name);
        free(newvars.items);
        if (bound) {
            fc->used_same = true;
            fc_query(r, SAME_RELATION, bound, val);
            return FC_OK;
        }
        return fr_bind(r, name, val) ? FC_OK : FC_ERR;
    }
    RBufV1 target = {0};
    int s = FC_OK;
    const char *jname = "metta:value#1";
    char *args[1] = {(char *)val};
    if (p->kind == ATOM_EXPR && !fc_native_pattern(p)) {
        size_t n = (size_t)p->expr.len;
        if (n > 12u) { free(newvars.items); return fc_refuse(fc, "%s", "a pattern of more than twelve elements"); }
        char ctor[48], tj[48];
        static const char *const cfns[13] = {NULL, "rc_metta_tuple_1", "rc_metta_tuple_2", "rc_metta_tuple_3",
            "rc_metta_tuple_4", "rc_metta_tuple_5", "rc_metta_tuple_6", "rc_metta_tuple_7", "rc_metta_tuple_8",
            "rc_metta_tuple_9", "rc_metta_tuple_10", "rc_metta_tuple_11", "rc_metta_tuple_12"};
        snprintf(ctor, sizeof ctor, "(%%tuple %zu)", n);
        snprintf(tj, sizeof tj, "metta:tuple#%zu", n);
        if (!fc_declare(fc, ctor, NAME_EXPRESSION, n)) { free(newvars.items); return FC_ERR; }
        char **kids = calloc(n ? n : 1u, sizeof *kids);
        for (size_t i = 0; i < n && s == FC_OK; i++) {
            RBufV1 b = {0};
            s = fc_bind_pattern(fc, r, p->expr.elems[i], &b, &newvars);
            kids[i] = (char *)b.bytes;
            if (s != FC_OK) { free(b.bytes); kids[i] = NULL; }
        }
        if (s == FC_OK) fc_app(&target, ctor, kids, n);
        fc_free_args(kids, n);
        free(kids);
        if (s == FC_OK) {
            jname = NULL;
            if (!fc_block(fc, tj, 1, cfns[n], "an expression read by a pattern of its elements (rc_metta_ops.h)")) s = FC_ERR;
            if (s == FC_OK) fc_call_into(r, tj, args, 1, (char *)target.bytes);
        }
    } else {
        s = fc_bind_pattern(fc, r, p, &target, &newvars);
        if (s == FC_OK && !fc_block(fc, jname, 1, "rc_metta_value", "a value matched by a pattern (rc_metta_ops.h)")) s = FC_ERR;
    }
    if (s == FC_OK && jname) fc_call_into(r, jname, args, 1, (char *)target.bytes);
    free(target.bytes);
    free(newvars.items);
    return s;
}

/* P bound to V's value in R; P of two elements and V (decons-atom X): the head by car-atom, the tail
 * by cdr-atom, each matched against its pattern (no pair is made; both have no value where
 * decons-atom has none) */
static int fc_bind(FnCV1 *fc, FnRuleV1 *r, const Atom *p, const Atom *v) {
    RBufV1 vb = {0};
    int s;
    if (p->kind == ATOM_EXPR && p->expr.len == 2u && !fc_native_pattern(p) && fc_head_is(v, "decons-atom", 2u)) {
        s = fc_expr(fc, r, v->expr.elems[1], &vb);
        for (int part = 0; part < 2 && s == FC_OK; part++) {
            bool bad = false;
            const char *op = fc_op(fc, part ? "cdr-atom" : "car-atom", 1u, &bad);
            if (!op || bad) { s = FC_ERR; break; }
            char *jn = str_printf("%s", op), *args[1] = {(char *)vb.bytes};
            RBufV1 val = {0};
            if (!jn || !fc_call(fc, r, jn, args, 1, &val)) s = FC_ERR;
            free(jn);
            if (s == FC_OK) s = fc_match(fc, r, p->expr.elems[part], (char *)val.bytes);
            free(val.bytes);
        }
    } else {
        s = fc_expr(fc, r, v, &vb);
        if (s == FC_OK) s = fc_match(fc, r, p, (char *)vb.bytes);
    }
    free(vb.bytes);
    return s;
}

static int fc_let(FnCV1 *fc, FnRuleV1 *r, const Atom *p, const Atom *v, const Atom *body, RBufV1 *out) {
    int s = fc_bind(fc, r, p, v);
    return s == FC_OK ? fc_expr(fc, r, body, out) : s;
}

/* ---- case: one judgment of exclusive rules ----
 * (case V ((P1 B1) ... (Pn Bn))) takes the first branch whose pattern matches V's value.  It is one
 * judgment J(V, the variables of the rule its bodies read), its rules exclusive, so that rulec's
 * decision DAG dispatches on V (a switch per place) and no order of the rules is needed:
 *   - branch i's rule is J(Pi, ..) ~> Bi, the premises of its body its own.  Where an earlier
 *     branch's pattern Pj overlaps Pi, the rule carries Pj's complement: at the first place where Pj
 *     has a constructor and Pi a variable, either a test that the value there has none of Pj's
 *     constructor (%ctor-different), or Pi refined to that constructor and compared further.  A
 *     refinement an earlier pattern covers has no rule (it never fires);
 *   - a branch whose complement splits it into several rules has its body as a judgment of its own,
 *     called from each (a body that is a variable or an atom is written into each);
 *   - a place whose patterns are tuples (an expression of N elements whatever its head) or booleans is
 *     read through a view, a premise of the rule: the view of the value there ~> the pattern made
 *     (%tuple N) or %true / %false; the complement tests the view's constructor;
 *   - V an expression of K elements whose patterns all have K elements (or are a variable) is matched
 *     column by column: the judgment takes the K values, and the whole expression for a variable.
 * This is first match lowered to positive rules by complement (Mettapedia GSLT/Control/Dispatch.lean,
 * lowered_iff): the tests are premises whose answers are decisions, a view a premise whose answer a
 * shape matches; branches whose patterns are pairwise apart need no complement (exclusiveLowered_iff). */

enum { FV_PLAIN = 0, FV_TUPLE, FV_TRUTH };

typedef struct FnPatV1 {
    const char *var;            /* a variable (ctor NULL): its name; NULL for a fresh one */
    const char *ctor;           /* a constructor: its spelling (atom_ctor_name) */
    int ckind;
    size_t arity;
    struct FnPatV1 **kids;
    int view;                   /* a constructor of a view (FV_TUPLE, FV_TRUTH) */
    bool columns;               /* the root of a column-wise case: no constructor of its own */
    const char *orig;           /* a constructor a refinement made of a variable: that variable */
    const char **gctor;         /* a variable: the constructors its value (its view's) has none of */
    size_t *garity;
    size_t ng;
    int gview;
} FnPatV1;

typedef struct {
    char *jname;          /* a body called from several rules: its judgment (else NULL) */
    FnNamesV1 pvars;      /* its pattern's variables, then ... */
    FnNamesV1 evars;      /* ... the variables of the rule it reads */
    const Atom *body;
    bool compiled;
} FnArmV1;

static void *fc_new(FnCV1 *fc, size_t n) {
    void *p = arena_alloc(&fc->arena, n ? n : 1u);
    if (p) memset(p, 0, n ? n : 1u);
    return p;
}

static const char *fc_keep(FnCV1 *fc, char *s) {
    if (!s) return NULL;
    size_t n = strlen(s) + 1u;
    char *k = arena_alloc(&fc->arena, n);
    if (k) memcpy(k, s, n);
    free(s);
    return k;
}

/* a variable of a case pattern without a name of its own: $_ (as the PeTTa lane reads it) */
static bool fc_anonymous(const char *name) { return !strcmp(name, "_"); }

/* a pattern of N elements whatever its head (a tuple: read through the view (%tuple N)), or -1 */
static long fc_tuple_pattern(const Atom *p) {
    if (p->kind != ATOM_EXPR || p->expr.len == 0) return -1;
    const Atom *h = p->expr.elems[0];
    if (h->kind == ATOM_SYMBOL && !fc_is_var(h)) return -1;
    return (long)p->expr.len;
}

/* P as a case pattern; SEEN its variables so far */
static FnPatV1 *fc_case_pat(FnCV1 *fc, const Atom *p, FnNamesV1 *seen) {
    FnPatV1 *x = fc_new(fc, sizeof *x);
    if (!x) return NULL;
    if (fc_is_var(p)) {
        const char *name = fc_var_name(p);
        if (fn_names_has(seen, name)) {
            if (fc_anonymous(name)) return x;
            fc_refuse(fc, "a case pattern names the variable %s twice", name);
            return NULL;
        }
        if (!fn_names_add(seen, name)) return NULL;
        x->var = name;
        return x;
    }
    int b = fc_bool_literal(p);
    if (b >= 0) {
        x->ctor = b ? "%true" : "%false";
        x->ckind = NAME_SYMBOL;
        x->view = FV_TRUTH;
        return x;
    }
    long n = fc_tuple_pattern(p);
    const Atom *const *elems = NULL;
    if (n >= 0) {
        char ctor[48];
        snprintf(ctor, sizeof ctor, "(%%tuple %ld)", n);
        x->ctor = fc_keep(fc, str_printf("%s", ctor));
        x->ckind = NAME_EXPRESSION;
        x->arity = (size_t)n;
        x->view = FV_TUPLE;
        elems = (const Atom *const *)p->expr.elems;
    } else {
        bool readable = p->kind == ATOM_SYMBOL || (p->kind == ATOM_EXPR && (p->expr.len == 0 || !fc_is_var(p->expr.elems[0]))) ||
                        (p->kind == ATOM_GROUNDED && (p->ground.gkind == GV_INT || p->ground.gkind == GV_STRING));
        if (!readable) {
            char *txt = atom_to_string(&fc->arena, (Atom *)p);
            fc_refuse(fc, "a case pattern this compilation does not read: %s", txt ? txt : "?");
            return NULL;
        }
        int kind;
        size_t arity;
        x->ctor = fc_keep(fc, atom_ctor_name(p, &kind, &arity, fc->error, fc->error_size));
        if (!x->ctor) return NULL;
        x->ckind = kind;
        x->arity = arity;
        if (arity) elems = (const Atom *const *)p->expr.elems + 1;
    }
    x->kids = fc_new(fc, x->arity * sizeof *x->kids);
    for (size_t i = 0; i < x->arity; i++)
        if (!(x->kids[i] = fc_case_pat(fc, elems[i], seen))) return NULL;
    return x;
}

/* the views of the places: NS the patterns' nodes at one place.  Tuples and booleans are read through
 * their views, () beside tuples is the tuple of none; a place may not mix them with constructors */
static int fc_case_views(FnCV1 *fc, FnPatV1 **ns, size_t n) {
    size_t ntuple = 0, nbool = 0, nother = 0, nempty = 0;
    for (size_t i = 0; i < n; i++) {
        const FnPatV1 *x = ns[i];
        if (!x->ctor || x->columns) continue;
        if (x->view == FV_TUPLE) ntuple++;
        else if (x->view == FV_TRUTH) nbool++;
        else if (!strcmp(x->ctor, "()")) nempty++;
        else nother++;
    }
    if (ntuple) ntuple += nempty; else nother += nempty;
    if ((ntuple || nbool) && (nother || (ntuple && nbool)))
        return fc_refuse(fc, "%s", "a case column whose patterns mix tuples or booleans with constructors");
    for (size_t i = 0; i < n && ntuple; i++)
        if (ns[i]->ctor && !strcmp(ns[i]->ctor, "()")) { ns[i]->ctor = "(%tuple 0)"; ns[i]->ckind = NAME_EXPRESSION; ns[i]->view = FV_TUPLE; }
    /* the places below: the children of each constructor */
    FnPatV1 **kids = fc_new(fc, (n ? n : 1u) * sizeof *kids);
    for (size_t i = 0; i < n; i++) {
        const FnPatV1 *x = ns[i];
        if (!x->ctor || !x->arity) continue;
        bool first = true;
        for (size_t j = 0; j < i && first; j++) if (ns[j]->ctor && !strcmp(ns[j]->ctor, x->ctor)) first = false;
        if (!first) continue;
        for (size_t k = 0; k < x->arity; k++) {
            size_t m = 0;
            for (size_t j = i; j < n; j++) if (ns[j]->ctor && !strcmp(ns[j]->ctor, x->ctor)) kids[m++] = ns[j]->kids[k];
            if (fc_case_views(fc, kids, m) != FC_OK) return FC_ERR;
        }
    }
    return FC_OK;
}

/* the constructors of X declared */
static bool fc_case_declare(FnCV1 *fc, const FnPatV1 *x) {
    if (x->ctor && !x->columns && !fc_declare(fc, x->ctor, x->ckind, x->arity)) return false;
    for (size_t k = 0; k < x->arity; k++) if (!fc_case_declare(fc, x->kids[k])) return false;
    return true;
}

/* how the earlier pattern A bears on B (a rule being made): APART when no value fits both (B's tests
 * exclude A's constructor somewhere, or the constructors differ); else AT is B's first variable where
 * A has a constructor (WITH), or NULL when A covers B */
static void fc_case_relate(const FnPatV1 *a, FnPatV1 *b, bool *apart, FnPatV1 **at, const FnPatV1 **with) {
    if (*apart || !a->ctor) return;
    if (!b->ctor) {
        for (size_t g = 0; g < b->ng; g++) if (!strcmp(b->gctor[g], a->ctor)) { *apart = true; return; }
        if (!*at) { *at = b; *with = a; }
        return;
    }
    if (strcmp(a->ctor, b->ctor) != 0) { *apart = true; return; }
    for (size_t k = 0; k < a->arity; k++) fc_case_relate(a->kids[k], b->kids[k], apart, at, with);
}

/* a copy of X; *CAT the copy of AT */
static FnPatV1 *fc_case_copy(FnCV1 *fc, const FnPatV1 *x, const FnPatV1 *at, FnPatV1 **cat) {
    FnPatV1 *c = fc_new(fc, sizeof *c);
    *c = *x;
    if (x == at) *cat = c;
    if (x->ng) {
        c->gctor = fc_new(fc, (x->ng + 1u) * sizeof *c->gctor);
        c->garity = fc_new(fc, (x->ng + 1u) * sizeof *c->garity);
        memcpy(c->gctor, x->gctor, x->ng * sizeof *c->gctor);
        memcpy(c->garity, x->garity, x->ng * sizeof *c->garity);
    }
    if (x->arity) {
        c->kids = fc_new(fc, x->arity * sizeof *c->kids);
        for (size_t k = 0; k < x->arity; k++) c->kids[k] = fc_case_copy(fc, x->kids[k], at, cat);
    }
    return c;
}

/* the rules of pattern B against the EARLIER patterns: B with the tests and refinements that exclude
 * every earlier one, into OUT (none when an earlier pattern covers B) */
typedef struct { FnPatV1 **items; size_t n, cap; } FnPatsV1;

static int fc_case_expand(FnCV1 *fc, FnPatV1 *b, FnPatV1 *const *earlier, size_t ne, FnPatsV1 *out) {
    for (size_t j = 0; j < ne; j++) {
        bool apart = false;
        FnPatV1 *at = NULL;
        const FnPatV1 *with = NULL;
        fc_case_relate(earlier[j], b, &apart, &at, &with);
        if (apart) continue;
        if (!at) return FC_OK;
        if (!with->columns) {
            /* the value there has none of the earlier constructor */
            FnPatV1 *g = NULL, *c = fc_case_copy(fc, b, at, &g);
            if (!g->gctor) {
                g->gctor = fc_new(fc, sizeof *g->gctor);
                g->garity = fc_new(fc, sizeof *g->garity);
            }
            g->gctor[g->ng] = with->ctor;
            g->garity[g->ng++] = with->arity;
            g->gview = with->view;
            if (fc_case_expand(fc, c, earlier, ne, out) != FC_OK) return FC_ERR;
        }
        /* or it has it, compared further */
        FnPatV1 *f = NULL, *c = fc_case_copy(fc, b, at, &f);
        f->orig = at->var;
        f->var = NULL;
        f->ctor = with->ctor;
        f->ckind = with->ckind;
        f->arity = with->arity;
        f->view = with->view;
        f->columns = with->columns;
        f->ng = 0;
        f->gctor = NULL;
        f->garity = NULL;
        f->kids = fc_new(fc, f->arity * sizeof *f->kids);
        for (size_t k = 0; k < f->arity; k++) f->kids[k] = fc_new(fc, sizeof *f->kids[k]);
        return fc_case_expand(fc, c, earlier, ne, out);
    }
    if (out->n >= 256u) return fc_refuse(fc, "%s", "a case whose first match needs more than 256 rules for one branch");
    return fc_push_ptr((const void ***)&out->items, &out->n, &out->cap, b) ? FC_OK : FC_ERR;
}

/* the premises a rule's left side asks: views (in the order of their places, outer first), then tests */
typedef struct {
    const char **vop;
    char **vval, **vtgt;
    size_t nv, capv;
    char **gval, **gskel;
    size_t ng, capg;
} FnCasePremsV1;

static size_t fc_case_view_slot(FnCasePremsV1 *w, const char *op, const char *val) {
    if (w->nv == w->capv) {
        size_t cap = w->capv ? 2u * w->capv : 8u;
        w->vop = realloc(w->vop, cap * sizeof *w->vop);
        w->vval = realloc(w->vval, cap * sizeof *w->vval);
        w->vtgt = realloc(w->vtgt, cap * sizeof *w->vtgt);
        w->capv = cap;
    }
    w->vop[w->nv] = op;
    w->vval[w->nv] = str_printf("%s", val);
    w->vtgt[w->nv] = NULL;
    return w->nv++;
}

static void fc_case_test(FnCasePremsV1 *w, const char *val, char *skel) {
    if (w->ng == w->capg) {
        size_t cap = w->capg ? 2u * w->capg : 8u;
        w->gval = realloc(w->gval, cap * sizeof *w->gval);
        w->gskel = realloc(w->gskel, cap * sizeof *w->gskel);
        w->capg = cap;
    }
    w->gval[w->ng] = str_printf("%s", val);
    w->gskel[w->ng++] = skel;
}

static void fc_case_prems_free(FnCasePremsV1 *w) {
    for (size_t i = 0; i < w->nv; i++) { free(w->vval[i]); free(w->vtgt[i]); }
    for (size_t i = 0; i < w->ng; i++) { free(w->gval[i]); free(w->gskel[i]); }
    free(w->vop); free(w->vval); free(w->vtgt); free(w->gval); free(w->gskel);
}

static const char *fc_case_view_op(FnCV1 *fc, int view) {
    if (view == FV_TUPLE)
        return fc_block(fc, "metta:tuple-view#1", 1, "rc_metta_tuple_view",
                        "an expression as the tuple of its elements, for a case's patterns (rc_metta_ops.h)") ? "metta:tuple-view#1" : NULL;
    if (!(fc_declare(fc, "%true", NAME_SYMBOL, 0) && fc_declare(fc, "%false", NAME_SYMBOL, 0))) return NULL;
    return fc_block(fc, "metta:truth-view#1", 1, "rc_metta_truth_view",
                    "a boolean as %true or %false, for a case's patterns (rc_metta_ops.h)") ? "metta:truth-view#1" : NULL;
}

/* the variable NAME of a left side, bound to itself */
static bool fc_case_bind_var(FnRuleV1 *r, const char *name, RBufV1 *out) {
    RBufV1 v = {0};
    fc_fvar(&v, name);
    bool ok = fr_add_var(r, name) && fr_bind(r, name, (char *)v.bytes);
    rb_puts(out, (char *)v.bytes);
    free(v.bytes);
    return ok;
}

/* X written as (part of) a left side or a view's target into OUT, its premises into W */
static int fc_case_write(FnCV1 *fc, FnRuleV1 *r, const FnPatV1 *x, bool viewed_here, RBufV1 *out, FnCasePremsV1 *w) {
    if (!x->ctor) {
        RBufV1 v = {0};
        if (x->var) { if (!fc_case_bind_var(r, x->var, &v)) { free(v.bytes); return FC_ERR; } }
        else {
            char *f = fc_fresh(fc, r, "o");
            if (!f) return FC_ERR;
            fc_fvar(&v, f);
            free(f);
        }
        rb_puts(out, (char *)v.bytes);
        if (x->ng) {
            RBufV1 gv = {0};
            if (x->gview) {
                const char *op = fc_case_view_op(fc, x->gview);
                char *wv = op ? fc_fresh(fc, r, "w") : NULL;
                if (!wv) { free(v.bytes); return FC_ERR; }
                fc_fvar(&gv, wv);
                free(wv);
                size_t slot = fc_case_view_slot(w, op, (char *)v.bytes);
                w->vtgt[slot] = str_printf("%s", (char *)gv.bytes);
            } else rb_puts(&gv, (char *)v.bytes);
            for (size_t g = 0; g < x->ng; g++) {
                char **sa = calloc(x->garity[g] ? x->garity[g] : 1u, sizeof *sa);
                for (size_t i = 0; i < x->garity[g]; i++) sa[i] = str_printf("%s", (char *)gv.bytes);
                RBufV1 sk = {0};
                fc_app(&sk, x->gctor[g], sa, x->garity[g]);
                fc_free_args(sa, x->garity[g]);
                free(sa);
                fc_case_test(w, (char *)gv.bytes, (char *)sk.bytes);
            }
            fc->used_ctor = true;
            free(gv.bytes);
        }
        free(v.bytes);
        return FC_OK;
    }
    if (x->view && !viewed_here) {
        /* the value here a variable, its view a premise whose target is the pattern */
        const char *op = fc_case_view_op(fc, x->view);
        if (!op) return FC_ERR;
        RBufV1 v = {0};
        if (x->orig) { if (!fc_case_bind_var(r, x->orig, &v)) { free(v.bytes); return FC_ERR; } }
        else {
            char *f = fc_fresh(fc, r, "o");
            if (!f) return FC_ERR;
            fc_fvar(&v, f);
            free(f);
        }
        rb_puts(out, (char *)v.bytes);
        size_t slot = fc_case_view_slot(w, op, (char *)v.bytes);
        free(v.bytes);
        RBufV1 t = {0};
        int s = fc_case_write(fc, r, x, true, &t, w);
        w->vtgt[slot] = (char *)t.bytes;
        return s;
    }
    if (!fc_declare(fc, x->ctor, x->ckind, x->arity)) return FC_ERR;
    char **kids = calloc(x->arity ? x->arity : 1u, sizeof *kids);
    if (!kids) return FC_ERR;
    int s = FC_OK;
    for (size_t i = 0; i < x->arity && s == FC_OK; i++) {
        RBufV1 k = {0};
        s = fc_case_write(fc, r, x->kids[i], false, &k, w);
        kids[i] = (char *)k.bytes;
    }
    RBufV1 me = {0};
    if (s == FC_OK) fc_app(&me, x->ctor, kids, x->arity);
    if (s == FC_OK && x->orig && !fc_anonymous(x->orig) && !fr_bind(r, x->orig, (char *)me.bytes)) s = FC_ERR;
    if (s == FC_OK) rb_puts(out, (char *)me.bytes);
    free(me.bytes);
    fc_free_args(kids, x->arity);
    free(kids);
    return s;
}

/* an arm's body judgment (a body several rules share), compiled once */
static int fc_arm(FnCV1 *fc, FnArmV1 *arm) {
    if (arm->compiled) return FC_OK;
    arm->compiled = true;
    FnRuleV1 r = {0};
    FnNamesV1 all = {0};
    for (size_t i = 0; i < arm->pvars.n; i++) fn_names_add(&all, arm->pvars.items[i]);
    for (size_t i = 0; i < arm->evars.n; i++) fn_names_add(&all, arm->evars.items[i]);
    for (size_t i = 0; i < all.n; i++) {
        RBufV1 v = {0};
        if (!fc_case_bind_var(&r, all.items[i], &v)) { free(v.bytes); fr_free(&r); free(all.items); return FC_ERR; }
        free(v.bytes);
    }
    RBufV1 lhs = {0}, rhs = {0};
    fc_helper_lhs(&lhs, arm->jname, NULL, 0, &all);
    int s = fc_expr(fc, &r, arm->body, &rhs);
    if (s == FC_OK) fc_rule(fc, &r, arm->jname, (char *)lhs.bytes, (char *)rhs.bytes);
    free(lhs.bytes);
    free(rhs.bytes);
    fr_free(&r);
    free(all.items);
    return s == FC_ERR ? FC_ERR : FC_OK;
}

/* an arm whose body is a variable or an atom: its value as it is, nothing to share, so it is written
 * into each of its rules */
static bool fc_arm_inline(const Atom *body) {
    if (fc_is_var(body) || body->kind == ATOM_SYMBOL) return true;
    if (body->kind == ATOM_GROUNDED) return body->ground.gkind == GV_INT || body->ground.gkind == GV_STRING;
    return body->kind == ATOM_EXPR && body->expr.len == 0;
}

/* one rule of the case's judgment JNAME: the left side of X (NCOL columns when column-wise), the
 * variables ENV, the whole WNAME (or NULL); the arm's body inline, or a call of its judgment */
static int fc_case_rule(FnCV1 *fc, const char *jname, const FnPatV1 *x, size_t ncol, const FnNamesV1 *env,
                        const char *wname, FnArmV1 *arm) {
    FnRuleV1 r = {0};
    FnCasePremsV1 w = {0};
    size_t n = ncol + env->n + (wname ? 1u : 0u);
    char **args = calloc(n ? n : 1u, sizeof *args);
    int s = args ? FC_OK : FC_ERR;
    if (s == FC_OK && x->columns) {
        for (size_t i = 0; i < ncol && s == FC_OK; i++) {
            RBufV1 a = {0};
            s = fc_case_write(fc, &r, x->kids[i], false, &a, &w);
            args[i] = (char *)a.bytes;
        }
    } else if (s == FC_OK && wname && !x->ctor) {
        /* a variable of a column-wise case: every column, the whole its value */
        for (size_t i = 0; i < ncol && s == FC_OK; i++) {
            char *f = fc_fresh(fc, &r, "o");
            RBufV1 a = {0};
            if (!f) s = FC_ERR; else fc_fvar(&a, f);
            free(f);
            args[i] = (char *)a.bytes;
        }
    } else if (s == FC_OK) {
        RBufV1 a = {0};
        s = fc_case_write(fc, &r, x, false, &a, &w);
        args[0] = (char *)a.bytes;
    }
    for (size_t i = 0; i < env->n && s == FC_OK; i++) {
        RBufV1 a = {0};
        if (!fc_case_bind_var(&r, env->items[i], &a)) s = FC_ERR;
        args[ncol + i] = (char *)a.bytes;
    }
    if (s == FC_OK && wname) {
        RBufV1 a = {0};
        fc_fvar(&a, wname);
        args[ncol + env->n] = (char *)a.bytes;
        if (!fr_add_var(&r, wname)) s = FC_ERR;
        const char *whole = x->columns ? x->orig : x->var;
        if (s == FC_OK && whole && !fc_anonymous(whole) && !fr_bind(&r, whole, (char *)a.bytes)) s = FC_ERR;
    }
    /* the premises: views, then tests */
    for (size_t i = 0; i < w.nv && s == FC_OK; i++) {
        char *va[1] = {w.vval[i]};
        fc_call_into(&r, w.vop[i], va, 1, w.vtgt[i]);
    }
    for (size_t i = 0; i < w.ng && s == FC_OK; i++) fc_query(&r, "%ctor-different", w.gval[i], w.gskel[i]);
    RBufV1 lhs = {0}, rhs = {0};
    if (s == FC_OK) fc_app(&lhs, jname, args, n);
    if (s == FC_OK && arm->jname) {
        /* the body's judgment, of the pattern's variables and the rule's it reads */
        if (s == FC_OK) s = fc_arm(fc, arm);
        bool live = s == FC_OK && fc_rules_of(fc, arm->jname) > 0;
        size_t na = arm->pvars.n + arm->evars.n;
        char **aa = calloc(na ? na : 1u, sizeof *aa);
        for (size_t k = 0; k < arm->pvars.n && live; k++) aa[k] = str_printf("%s", fr_env(&r, arm->pvars.items[k]));
        for (size_t k = 0; k < arm->evars.n && live; k++) aa[arm->pvars.n + k] = str_printf("%s", fr_env(&r, arm->evars.items[k]));
        if (live && !fc_call(fc, &r, arm->jname, aa, na, &rhs)) s = FC_ERR;
        if (live && s == FC_OK) fc_rule(fc, &r, jname, (char *)lhs.bytes, (char *)rhs.bytes);
        fc_free_args(aa, na);
        free(aa);
    } else if (s == FC_OK) {
        s = fc_expr(fc, &r, arm->body, &rhs);
        if (s == FC_OK) fc_rule(fc, &r, jname, (char *)lhs.bytes, (char *)rhs.bytes);
    }
    free(lhs.bytes);
    free(rhs.bytes);
    if (args) { fc_free_args(args, n); free(args); }
    fc_case_prems_free(&w);
    fr_free(&r);
    return s == FC_ERR ? FC_ERR : FC_OK;   /* a body of no value: no rule, as a branch of none */
}

static int fc_case(FnCV1 *fc, FnRuleV1 *r, const Atom *scrutinee, const Atom *branches, RBufV1 *out) {
    if (branches->kind != ATOM_EXPR) return fc_refuse(fc, "%s", "a case whose branches are no list");
    size_t nb = (size_t)branches->expr.len;
    for (size_t i = 0; i < nb; i++) {
        const Atom *b = branches->expr.elems[i];
        if (b->kind != ATOM_EXPR || b->expr.len != 2u) return fc_refuse(fc, "%s", "a case branch that is no (PATTERN BODY)");
    }
    /* a scrutinee of K elements whose head is not a symbol, every pattern a variable or of K elements:
     * matched column by column */
    size_t k = 0;
    bool columns = scrutinee->kind == ATOM_EXPR && scrutinee->expr.len > 0 &&
                   (scrutinee->expr.elems[0]->kind != ATOM_SYMBOL || fc_is_var(scrutinee->expr.elems[0]));
    if (columns) {
        k = (size_t)scrutinee->expr.len;
        for (size_t i = 0; i < nb && columns; i++) {
            const Atom *p = branches->expr.elems[i]->expr.elems[0];
            if (fc_is_var(p)) continue;
            columns = p->kind == ATOM_EXPR && (size_t)p->expr.len == k;
        }
    }
    size_t ncol = columns ? k : 1u;
    char **vals = calloc(ncol, sizeof *vals);
    if (!vals) return FC_ERR;
    int s = columns ? fc_args(fc, r, (const Atom *const *)scrutinee->expr.elems, k, vals) : FC_OK;
    if (!columns) {
        RBufV1 v = {0};
        s = fc_expr(fc, r, scrutinee, &v);
        vals[0] = (char *)v.bytes;
        if (s != FC_OK) { free(v.bytes); vals[0] = NULL; }
    }
    if (s != FC_OK) { free(vals); return s; }
    /* the patterns, their places' views, and the branches' variables */
    FnPatV1 **pats = fc_new(fc, (nb ? nb : 1u) * sizeof *pats);
    FnArmV1 *arms = calloc(nb ? nb : 1u, sizeof *arms);
    const Atom **bodies = calloc(nb ? nb : 1u, sizeof *bodies);
    FnNamesV1 env = {0};
    if (!(pats && arms && bodies)) s = FC_ERR;
    bool whole = false;
    for (size_t i = 0; i < nb && s == FC_OK; i++) {
        const Atom *p = branches->expr.elems[i]->expr.elems[0];
        bodies[i] = branches->expr.elems[i]->expr.elems[1];
        arms[i].body = bodies[i];
        FnNamesV1 seen = {0};
        if (columns && !fc_is_var(p)) {
            FnPatV1 *x = fc_new(fc, sizeof *x);
            x->ctor = "%columns";
            x->columns = true;
            x->arity = k;
            x->kids = fc_new(fc, k * sizeof *x->kids);
            for (size_t c = 0; c < k && s == FC_OK; c++)
                if (!(x->kids[c] = fc_case_pat(fc, p->expr.elems[c], &seen))) s = FC_ERR;
            pats[i] = x;
        } else {
            if (columns) whole = true;
            if (!(pats[i] = fc_case_pat(fc, p, &seen))) s = FC_ERR;
        }
        for (size_t q = 0; q < seen.n && s == FC_OK; q++) {
            if (fr_env(r, seen.items[q]))
                s = fc_refuse(fc, "a case pattern names %s, a variable bound before it (the PeTTa lane would compare it)", seen.items[q]);
            else if (!fc_anonymous(seen.items[q])) fn_names_add(&arms[i].pvars, seen.items[q]);
        }
        free(seen.items);
    }
    if (s == FC_OK) s = fc_case_views(fc, pats, nb);
    for (size_t i = 0; i < nb && s == FC_OK; i++) if (!fc_case_declare(fc, pats[i])) s = FC_ERR;
    if (s == FC_OK && !fc_env_of(r, bodies, nb, &env)) s = FC_ERR;
    for (size_t i = 0; i < nb && s == FC_OK; i++) {
        const Atom *one[1] = {bodies[i]};
        FnNamesV1 all = {0};
        if (fc_env_of(r, one, 1, &all))
            for (size_t q = 0; q < all.n; q++) if (!fn_names_has(&arms[i].pvars, all.items[q])) fn_names_add(&arms[i].evars, all.items[q]);
        free(all.items);
    }
    /* the judgment: the columns, the variables of the rule the bodies read, the whole */
    char *wname = whole && s == FC_OK ? str_printf("%%whole%zu", fc->fresh++) : NULL;
    char *jname = s == FC_OK ? fc_helper(fc, "case", ncol + env.n + (wname ? 1u : 0u)) : NULL;
    if (s == FC_OK && !jname) s = FC_ERR;
    /* each branch's rules: its pattern against the earlier ones */
    for (size_t i = 0; i < nb && s == FC_OK; i++) {
        FnPatsV1 rs = {0};
        s = fc_case_expand(fc, pats[i], pats, i, &rs);
        if (s == FC_OK && rs.n > 1u && !fc_arm_inline(bodies[i])) {
            arms[i].jname = fc_helper(fc, "arm", arms[i].pvars.n + arms[i].evars.n);
            if (!arms[i].jname) s = FC_ERR;
        }
        for (size_t q = 0; q < rs.n && s == FC_OK; q++) s = fc_case_rule(fc, jname, rs.items[q], ncol, &env, wname, &arms[i]);
        free(rs.items);
    }
    /* a case none of whose branches has a value has none */
    bool live = s == FC_OK && fc_rules_of(fc, jname) > 0;
    /* the call: the columns' values, the variables' values, the whole */
    if (live) {
        size_t n = ncol + env.n + (wname ? 1u : 0u);
        char **args = calloc(n ? n : 1u, sizeof *args);
        if (!args) s = FC_ERR;
        for (size_t i = 0; i < ncol && s == FC_OK; i++) args[i] = str_printf("%s", vals[i]);
        for (size_t i = 0; i < env.n && s == FC_OK; i++) args[ncol + i] = str_printf("%s", fr_env(r, env.items[i]));
        if (s == FC_OK && wname) {
            RBufV1 wb = {0};
            if (!fc_build_expr(fc, r, vals, k, &wb)) s = FC_ERR;
            args[ncol + env.n] = (char *)wb.bytes;
        }
        if (s == FC_OK && !fc_call(fc, r, jname, args, n, out)) s = FC_ERR;
        if (args) { fc_free_args(args, n); free(args); }
    }
    for (size_t i = 0; i < nb && arms; i++) { free(arms[i].jname); free(arms[i].pvars.items); free(arms[i].evars.items); }
    free(arms);
    free(bodies);
    free(jname);
    free(wname);
    free(env.items);
    fc_free_args(vals, ncol);
    free(vals);
    return s == FC_OK && !live ? FC_FAIL : s;
}

/* ---- expressions ---- */

static void fc_queue(FnCV1 *fc, FnDefV1 *d) {
    if (d->queued) return;
    d->queued = true;
    if (fc->nqueue == fc->capqueue) {
        size_t cap = fc->capqueue ? 2u * fc->capqueue : 64u;
        size_t *g = realloc(fc->queue, cap * sizeof *g);
        if (!g) return;
        fc->queue = g;
        fc->capqueue = cap;
    }
    fc->queue[fc->nqueue++] = (size_t)(d - fc->defs);
}

/* ---- the programs' effects ---- */

/* the block JNAME (C function CFN) applied to the arguments ES; DATA says which are data (read, never
 * evaluated: a state's or a space's name, an atom added) */
static int fc_effect(FnCV1 *fc, FnRuleV1 *r, const char *jname, const char *cfn, const char *why,
                     const Atom *const *es, size_t n, uint32_t data, RBufV1 *out) {
    char **args = calloc(n ? n : 1u, sizeof *args);
    if (!args) return FC_ERR;
    int s = FC_OK;
    for (size_t i = 0; i < n && s == FC_OK; i++) {
        RBufV1 b = {0};
        s = (data & (1u << i)) ? fc_data(fc, r, es[i], &b) : fc_expr(fc, r, es[i], &b);
        args[i] = (char *)b.bytes;
        if (s != FC_OK) { free(b.bytes); args[i] = NULL; }
    }
    if (s == FC_OK && !(fc_block(fc, jname, n, cfn, why) && fc_call(fc, r, jname, args, n, out))) s = FC_ERR;
    fc_free_args(args, n);
    free(args);
    return s;
}

/* X with each free variable of NAMES (N of them) replaced by its value in VALS */
static Atom *fc_subst(FnCV1 *fc, const Atom *x, const char *const *names, Atom *const *vals, size_t n) {
    if (fc_is_var(x)) {
        const char *v = fc_var_name(x);
        for (size_t i = 0; i < n; i++) if (!strcmp(names[i], v)) return vals[i];
        return (Atom *)x;
    }
    if (x->kind != ATOM_EXPR || x->expr.len == 0) return (Atom *)x;
    Atom **el = arena_alloc(&fc->arena, (size_t)x->expr.len * sizeof *el);
    bool same = true;
    for (CettaExprIndex i = 0; i < x->expr.len; i++) {
        el[i] = fc_subst(fc, x->expr.elems[i], names, vals, n);
        if (el[i] != x->expr.elems[i]) same = false;
    }
    return same ? (Atom *)x : atom_expr(&fc->arena, el, x->expr.len);
}

static bool fc_has_var(const Atom *x) {
    if (fc_is_var(x)) return true;
    if (x->kind != ATOM_EXPR) return false;
    for (CettaExprIndex i = 0; i < x->expr.len; i++) if (fc_has_var(x->expr.elems[i])) return true;
    return false;
}

/* A ground value a fact table's rules can name as a pattern: a symbol (not a boolean), a string, an
 * integer, or an expression headed by a symbol over such values (as a case column reads constructors) */
static bool fc_table_key(const Atom *x) {
    if (fc_is_var(x)) return false;
    if (x->kind == ATOM_SYMBOL) return fc_bool_literal(x) < 0;
    if (x->kind == ATOM_GROUNDED) return x->ground.gkind == GV_INT || x->ground.gkind == GV_STRING;
    if (x->kind != ATOM_EXPR || x->expr.len == 0 || x->expr.elems[0]->kind != ATOM_SYMBOL || fc_is_var(x->expr.elems[0]))
        return false;
    for (CettaExprIndex i = 1; i < x->expr.len; i++) if (!fc_table_key(x->expr.elems[i])) return false;
    return true;
}

/* the pattern of a ground key, its constructors declared */
static int fc_table_pattern(FnCV1 *fc, const Atom *x, RBufV1 *out) {
    int kind;
    size_t arity;
    char *name = atom_ctor_name(x, &kind, &arity, fc->error, fc->error_size);
    if (!name || !fc_declare(fc, name, kind, arity)) { free(name); return FC_ERR; }
    char **kids = calloc(arity ? arity : 1u, sizeof *kids);
    int s = kids ? FC_OK : FC_ERR;
    for (size_t i = 0; i < arity && s == FC_OK; i++) {
        RBufV1 k = {0};
        s = fc_table_pattern(fc, x->expr.elems[i + 1u], &k);
        kids[i] = (char *)k.bytes;
    }
    if (s == FC_OK) fc_app(out, name, kids, arity);
    if (kids) { for (size_t i = 0; i < arity; i++) free(kids[i]); free(kids); }
    free(name);
    return s;
}

/* The facts' templates grouped by their keys (the values at the pattern's bound positions), every key
 * and template ground: ONE judgment F(K1 .. Kb) of the keys, its rules exclusive, so that rulec builds
 * one decision DAG of them (a switch per position) where a first-match case would make a judgment of
 * every node of its tree.  A rule per key gives its group's templates as a quoted list; for each prefix
 * of the keys (the empty one first) a rule gives () where the value at the next position is none of
 * the keys' there (ctor-different against each).  The call F(values at the bound positions) is the
 * match's value. */
static int fc_facts_table(FnCV1 *fc, FnRuleV1 *r, const Atom *pat, const size_t *bound_pos, size_t nbound,
                          const Atom **fs, Atom **inst, size_t nf, const size_t *group, const size_t *gstart,
                          size_t ng, RBufV1 *out) {
    char *jname = fc_helper(fc, "facts", nbound);
    if (!jname) return FC_ERR;
    int s = FC_OK;
    Atom *quote = atom_symbol(&fc->arena, "quote");
    /* the rule of each key */
    for (size_t g = 0; g < ng && s == FC_OK; g++) {
        FnRuleV1 rr = {0};
        char **args = calloc(nbound, sizeof *args);
        if (!args) { s = FC_ERR; break; }
        for (size_t b = 0; b < nbound && s == FC_OK; b++) {
            RBufV1 p = {0};
            s = fc_table_pattern(fc, fs[gstart[g]]->expr.elems[bound_pos[b]], &p);
            args[b] = (char *)p.bytes;
        }
        size_t m = 0;
        Atom **items = arena_alloc(&fc->arena, nf * sizeof *items);
        for (size_t j = gstart[g]; j < nf; j++) if (group[j] == g) items[m++] = inst[j];
        Atom *q[2] = {quote, atom_expr(&fc->arena, items, (CettaExprLen)m)};
        RBufV1 lhs = {0}, rhs = {0};
        if (s == FC_OK) s = fc_expr(fc, &rr, atom_expr(&fc->arena, q, 2u), &rhs);
        if (s == FC_OK) {
            fc_app(&lhs, jname, args, nbound);
            fc_rule(fc, &rr, jname, (char *)lhs.bytes, (char *)rhs.bytes);
        }
        free(lhs.bytes);
        free(rhs.bytes);
        fc_free_args(args, nbound);
        free(args);
        fr_free(&rr);
    }
    /* the rule of each prefix of the keys, where the value at the position after it is no key's there */
    for (size_t L = 0; L < nbound && s == FC_OK; L++) {
        for (size_t g = 0; g < ng && s == FC_OK; g++) {
            /* the prefix of key g, once: the first key that has it */
            bool first = true;
            for (size_t h = 0; h < g && first; h++) {
                bool same = true;
                for (size_t b = 0; b < L && same; b++)
                    same = atom_eq(fs[gstart[h]]->expr.elems[bound_pos[b]], fs[gstart[g]]->expr.elems[bound_pos[b]]);
                if (same) first = false;
            }
            if (!first) continue;
            FnRuleV1 rr = {0};
            char **args = calloc(nbound, sizeof *args);
            char **vars = calloc(nbound, sizeof *vars);
            if (!args || !vars) { free(args); free(vars); s = FC_ERR; break; }
            for (size_t b = 0; b < nbound && s == FC_OK; b++) {
                RBufV1 p = {0};
                if (b < L) s = fc_table_pattern(fc, fs[gstart[g]]->expr.elems[bound_pos[b]], &p);
                else {
                    vars[b] = str_printf("%%f%zu", fc->fresh++);
                    if (!vars[b] || !fr_add_var(&rr, vars[b])) s = FC_ERR;
                    else fc_fvar(&p, vars[b]);
                }
                args[b] = (char *)p.bytes;
            }
            /* the values the keys with this prefix have at position L, each once */
            for (size_t h = g; h < ng && s == FC_OK; h++) {
                bool same = true;
                for (size_t b = 0; b < L && same; b++)
                    same = atom_eq(fs[gstart[h]]->expr.elems[bound_pos[b]], fs[gstart[g]]->expr.elems[bound_pos[b]]);
                if (!same) continue;
                const Atom *v = fs[gstart[h]]->expr.elems[bound_pos[L]];
                bool seen = false;
                for (size_t e = g; e < h && !seen; e++) {
                    bool pe = true;
                    for (size_t b = 0; b < L && pe; b++)
                        pe = atom_eq(fs[gstart[e]]->expr.elems[bound_pos[b]], fs[gstart[g]]->expr.elems[bound_pos[b]]);
                    if (pe && atom_eq(fs[gstart[e]]->expr.elems[bound_pos[L]], (Atom *)v)) seen = true;
                }
                if (seen) continue;
                int kind;
                size_t arity;
                char *name = atom_ctor_name(v, &kind, &arity, fc->error, fc->error_size);
                if (!name) { s = FC_ERR; break; }
                RBufV1 sk = {0};
                char **sa = calloc(arity ? arity : 1u, sizeof *sa);
                for (size_t i = 0; i < arity && sa; i++) sa[i] = str_printf("%s", args[L]);
                fc_app(&sk, name, sa, arity);
                fc_query(&rr, "%ctor-different", args[L], (char *)sk.bytes);
                fc->used_ctor = true;
                if (sa) { fc_free_args(sa, arity); free(sa); }
                free(sk.bytes);
                free(name);
            }
            RBufV1 lhs = {0}, rhs = {0};
            if (s == FC_OK) s = fc_expr(fc, &rr, atom_expr(&fc->arena, NULL, 0u), &rhs);
            if (s == FC_OK) {
                fc_app(&lhs, jname, args, nbound);
                fc_rule(fc, &rr, jname, (char *)lhs.bytes, (char *)rhs.bytes);
            }
            free(lhs.bytes);
            free(rhs.bytes);
            for (size_t b = 0; b < nbound; b++) free(vars[b]);
            free(vars);
            fc_free_args(args, nbound);
            free(args);
            fr_free(&rr);
        }
    }
    /* the call: F(the values at the bound positions) */
    if (s == FC_OK) {
        char **args = calloc(nbound, sizeof *args);
        if (!args) s = FC_ERR;
        for (size_t b = 0; b < nbound && s == FC_OK; b++) {
            RBufV1 v = {0};
            s = fc_data(fc, r, pat->expr.elems[bound_pos[b]], &v);
            args[b] = (char *)v.bytes;
        }
        if (s == FC_OK && !fc_call(fc, r, jname, args, nbound, out)) s = FC_ERR;
        if (args) { fc_free_args(args, nbound); free(args); }
    }
    free(jname);
    return s;
}

/* (collapse (match &self PATTERN TEMPLATE)) over the programs' facts: the templates of the facts of
 * PATTERN's relation that match it, in the facts' order.  A position of the pattern that is data (or
 * a variable bound before) must equal the fact's there; a new variable takes the fact's value.  The
 * facts are grouped by their values at the variables bound before, and read as a dispatch on those
 * values (a case), each group's templates a list. */
static int fc_facts(FnCV1 *fc, FnRuleV1 *r, const Atom *pat, const Atom *tmpl, RBufV1 *out) {
    if (pat->kind != ATOM_EXPR || pat->expr.len == 0 || pat->expr.elems[0]->kind != ATOM_SYMBOL || fc_is_var(pat->expr.elems[0]))
        return fc_refuse(fc, "%s", "a match of the programs' facts by a pattern that names no relation");
    const char *rel = atom_name_cstr(pat->expr.elems[0]);
    CettaExprLen len = pat->expr.len;
    size_t nfree = 0, nbound = 0;
    const char **free_names = arena_alloc(&fc->arena, (size_t)len * sizeof *free_names);
    size_t *free_pos = arena_alloc(&fc->arena, (size_t)len * sizeof *free_pos);
    size_t *bound_pos = arena_alloc(&fc->arena, (size_t)len * sizeof *bound_pos);
    for (CettaExprIndex i = 1; i < len; i++) {
        const Atom *a = pat->expr.elems[i];
        if (fc_is_var(a) && !fr_env(r, fc_var_name(a))) {
            for (size_t k = 0; k < nfree; k++)
                if (!strcmp(free_names[k], fc_var_name(a))) return fc_refuse(fc, "%s", "a match of the facts that names a new variable twice");
            free_names[nfree] = fc_var_name(a);
            free_pos[nfree++] = (size_t)i;
        } else if (fc_is_var(a)) {
            bound_pos[nbound++] = (size_t)i;
        } else if (fc_has_var(a)) {
            return fc_refuse(fc, "%s", "a match of the facts by a pattern with a variable inside a part");
        }
    }
    /* the facts of the relation that agree with the pattern's data */
    size_t nf = 0;
    const Atom **fs = arena_alloc(&fc->arena, (fc->nfacts ? fc->nfacts : 1u) * sizeof *fs);
    for (size_t j = 0; j < fc->nfacts; j++) {
        const Atom *f = fc->facts[j];
        if (f->expr.len != len || strcmp(atom_name_cstr(f->expr.elems[0]), rel) != 0) continue;
        bool ok = true;
        for (CettaExprIndex i = 1; i < len && ok; i++) {
            const Atom *a = pat->expr.elems[i];
            if (!fc_is_var(a) && !atom_eq((Atom *)a, f->expr.elems[i])) ok = false;
        }
        if (ok) fs[nf++] = f;
    }
    {
        bool any = false;
        for (size_t j = 0; j < fc->nfacts && !any; j++)
            if (fc->facts[j]->expr.len == len && !strcmp(atom_name_cstr(fc->facts[j]->expr.elems[0]), rel)) any = true;
        if (!any) return fc_refuse(fc, "it matches the facts of %s, which no program states (a fact added while the program runs is no fact of the programs)", rel);
    }
    /* each fact's template */
    Atom **inst = arena_alloc(&fc->arena, (nf ? nf : 1u) * sizeof *inst);
    Atom **vals = arena_alloc(&fc->arena, (nfree ? nfree : 1u) * sizeof *vals);
    for (size_t j = 0; j < nf; j++) {
        for (size_t k = 0; k < nfree; k++) vals[k] = fs[j]->expr.elems[free_pos[k]];
        inst[j] = fc_subst(fc, tmpl, free_names, vals, nfree);
    }
    Atom *quote = atom_symbol(&fc->arena, "quote");
    if (!nbound) {
        Atom *q[2] = {quote, atom_expr(&fc->arena, inst, (CettaExprLen)nf)};
        return fc_expr(fc, r, atom_expr(&fc->arena, q, 2u), out);
    }
    /* the groups: a key per distinct tuple of values at the bound positions, in first order */
    Atom **keys = arena_alloc(&fc->arena, (nf ? nf : 1u) * sizeof *keys);
    size_t *gstart = arena_alloc(&fc->arena, (nf ? nf : 1u) * sizeof *gstart), ng = 0;
    size_t *group = arena_alloc(&fc->arena, (nf ? nf : 1u) * sizeof *group);
    for (size_t j = 0; j < nf; j++) {
        Atom *key;
        if (nbound == 1) key = fs[j]->expr.elems[bound_pos[0]];
        else {
            Atom **kv = arena_alloc(&fc->arena, nbound * sizeof *kv);
            for (size_t b = 0; b < nbound; b++) kv[b] = fs[j]->expr.elems[bound_pos[b]];
            key = atom_expr(&fc->arena, kv, (CettaExprLen)nbound);
        }
        size_t g = 0;
        while (g < ng && !atom_eq(keys[g], key)) g++;
        if (g == ng) { keys[ng] = key; gstart[ng] = j; ng++; }
        group[j] = g;
    }
    /* ground keys and templates: one judgment of the keys (fc_facts_table) */
    bool table = true;
    for (size_t j = 0; j < nf && table; j++) {
        if (fc_has_var(inst[j])) table = false;
        for (size_t b = 0; b < nbound && table; b++) if (!fc_table_key(fs[j]->expr.elems[bound_pos[b]])) table = false;
    }
    if (table) return fc_facts_table(fc, r, pat, bound_pos, nbound, fs, inst, nf, group, gstart, ng, out);
    Atom **branches = arena_alloc(&fc->arena, (ng + 1u) * sizeof *branches);
    for (size_t g = 0; g < ng; g++) {
        size_t m = 0;
        Atom **items = arena_alloc(&fc->arena, nf * sizeof *items);
        for (size_t j = gstart[g]; j < nf; j++) if (group[j] == g) items[m++] = inst[j];
        Atom *q[2] = {quote, atom_expr(&fc->arena, items, (CettaExprLen)m)};
        Atom *br[2] = {keys[g], atom_expr(&fc->arena, q, 2u)};
        branches[g] = atom_expr(&fc->arena, br, 2u);
    }
    char vname[32];
    snprintf(vname, sizeof vname, "%%facts%zu", fc->synth++);
    Atom *none[2] = {atom_var(&fc->arena, vname), atom_expr(&fc->arena, NULL, 0u)};
    branches[ng] = atom_expr(&fc->arena, none, 2u);
    Atom *scrut;
    if (nbound == 1) scrut = pat->expr.elems[bound_pos[0]];
    else {
        Atom **sv = arena_alloc(&fc->arena, nbound * sizeof *sv);
        for (size_t b = 0; b < nbound; b++) sv[b] = pat->expr.elems[bound_pos[b]];
        scrut = atom_expr(&fc->arena, sv, (CettaExprLen)nbound);
    }
    Atom *cs[3] = {atom_symbol(&fc->arena, "case"), scrut, atom_expr(&fc->arena, branches, (CettaExprLen)(ng + 1u))};
    return fc_expr(fc, r, atom_expr(&fc->arena, cs, 3u), out);
}

/* X with each variable not bound before replaced by (%var K), K numbered in NAMES */
static Atom *fc_placeholders(FnCV1 *fc, FnRuleV1 *r, const Atom *x, const char **names, size_t *n) {
    if (fc_is_var(x)) {
        const char *v = fc_var_name(x);
        if (fr_env(r, v)) return (Atom *)x;
        size_t k = 0;
        while (k < *n && strcmp(names[k], v)) k++;
        if (k == *n) names[(*n)++] = v;
        Atom *ph[2] = {atom_symbol(&fc->arena, "%var"), atom_int(&fc->arena, (int64_t)k)};
        return atom_expr(&fc->arena, ph, 2u);
    }
    if (x->kind != ATOM_EXPR || x->expr.len == 0) return (Atom *)x;
    Atom **el = arena_alloc(&fc->arena, (size_t)x->expr.len * sizeof *el);
    for (CettaExprIndex i = 0; i < x->expr.len; i++) el[i] = fc_placeholders(fc, r, x->expr.elems[i], names, n);
    return atom_expr(&fc->arena, el, x->expr.len);
}

static size_t fc_count_vars(const Atom *x) {
    if (fc_is_var(x)) return 1u;
    if (x->kind != ATOM_EXPR) return 0u;
    size_t n = 0;
    for (CettaExprIndex i = 0; i < x->expr.len; i++) n += fc_count_vars(x->expr.elems[i]);
    return n;
}

/* the C name of the host's block for the function NAME of N arguments: rc_host_NAME_N, every
 * character but a letter or a digit an underscore */
static char *fc_host_cfn(const char *name, size_t n) {
    size_t len = strlen(name);
    char *c = malloc(len + 48u);
    if (!c) return NULL;
    size_t at = (size_t)snprintf(c, len + 48u, "rc_host_");
    for (size_t i = 0; i < len; i++) {
        unsigned char ch = (unsigned char)name[i];
        c[at++] = (char)(((ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9')) ? ch : '_');
    }
    snprintf(c + at, len + 48u - at, "_%zu", n);
    return c;
}

/* whether NAME of ARITY is among NSS: a namespace NS (every undefined function NS...) or one function
 * NAME#ARITY */
static bool fc_in_namespaces(char *const *nss, size_t n, const char *name, size_t arity) {
    char exact[256];
    snprintf(exact, sizeof exact, "%s#%zu", name, arity);
    for (size_t i = 0; i < n; i++) {
        const char *ns = nss[i];
        if (strchr(ns, '#') ? !strcmp(ns, exact) : !strncmp(name, ns, strlen(ns))) return true;
    }
    return false;
}
/* a host's block: of a host's namespace */
static bool fc_host_namespace(const char *name, size_t arity) {
    return fc_in_namespaces(g_rulec_host_namespaces, g_rulec_host_namespace_count, name, arity);
}

static int fc_expr(FnCV1 *fc, FnRuleV1 *r, const Atom *e, RBufV1 *out) {
    if (e->kind != ATOM_EXPR || e->expr.len == 0) return fc_data(fc, r, e, out);
    const Atom *h = e->expr.elems[0];
    if (h->kind != ATOM_SYMBOL || fc_is_var(h)) {
        /* an expression whose head is not a symbol: its elements evaluated */
        size_t n = (size_t)e->expr.len;
        char **args = calloc(n, sizeof *args);
        int s = args ? fc_args(fc, r, (const Atom *const *)e->expr.elems, n, args) : FC_ERR;
        if (s == FC_OK) {
            if (!fc_build_expr(fc, r, args, n, out)) s = FC_ERR;
            fc_free_args(args, n);
        }
        free(args);
        return s;
    }
    const char *name = atom_name_cstr((Atom *)h);
    size_t arity = (size_t)e->expr.len - 1u;
    Atom *const *argv = e->expr.elems + 1;
    if (!strcmp(name, "if") && arity == 3u) return fc_if(fc, r, argv[0], argv[1], argv[2], out);
    if (!strcmp(name, "let") && arity == 3u) return fc_let(fc, r, argv[0], argv[1], argv[2], out);
    if (!strcmp(name, "let*") && arity == 2u) {
        const Atom *bs = argv[0];
        if (bs->kind != ATOM_EXPR) return fc_refuse(fc, "%s", "a let* whose bindings are no list");
        if (bs->expr.len == 0) return fc_expr(fc, r, argv[1], out);
        for (CettaExprIndex i = 0; i < bs->expr.len; i++) {
            const Atom *b = bs->expr.elems[i];
            if (b->kind != ATOM_EXPR || b->expr.len != 2u) return fc_refuse(fc, "%s", "a let* binding that is no (PATTERN VALUE)");
            int s = fc_bind(fc, r, b->expr.elems[0], b->expr.elems[1]);
            if (s != FC_OK) return s;
        }
        return fc_expr(fc, r, argv[1], out);
    }
    if (!strcmp(name, "case") && arity == 2u) return fc_case(fc, r, argv[0], argv[1], out);
    if (!strcmp(name, "quote") && arity == 1u) return fc_data(fc, r, argv[0], out);
    /* a compiled evaluation raises nothing (each operation answers a value or none): catching what
     * it raises is the evaluation itself */
    if (!strcmp(name, "catch") && arity == 1u) return fc_expr(fc, r, argv[0], out);
    if (!strcmp(name, "empty") && arity == 0u) return FC_FAIL;
    if (!strcmp(name, "and") && arity == 2u) {
        Atom *f = atom_symbol(&fc->arena, "false");
        return fc_if(fc, r, argv[0], argv[1], f, out);
    }
    if (!strcmp(name, "or") && arity == 2u) {
        Atom *t = atom_symbol(&fc->arena, "true");
        return fc_if(fc, r, argv[0], t, argv[1], out);
    }
    if (!strcmp(name, "not") && arity == 1u) {
        return fc_if(fc, r, argv[0], atom_symbol(&fc->arena, "false"), atom_symbol(&fc->arena, "true"), out);
    }
    if (!strcmp(name, "!=") && arity == 2u)
        return fc_if(fc, r, e, atom_symbol(&fc->arena, "true"), atom_symbol(&fc->arena, "false"), out);
    if (!strcmp(name, "==") && arity == 2u) {
        char *ab[2] = {NULL, NULL};
        int st = fc_args(fc, r, (const Atom *const *)argv, 2, ab);
        if (st != FC_OK) return st;
        bool ok = fc_block(fc, "metta:==#2", 2, "rc_metta_same", "whether two atoms are the same (rc_metta_ops.h)") &&
                  fc_call(fc, r, "metta:==#2", ab, 2, out);
        fc_free_args(ab, 2);
        return ok ? FC_OK : FC_ERR;
    }
    /* the programs' states and spaces (fc_directive), their facts, a nested run of the module's entry,
     * a native operation of CeTTa's libraries */
    if (!strcmp(name, "get-state") && arity == 1u && argv[0]->kind == ATOM_SYMBOL && fc_state(fc, atom_name_cstr(argv[0])) >= 0) {
        FnDefV1 *init = fc_def(fc, "metta:state-init", 1u);
        if (init) fc_queue(fc, init);
        return fc_effect(fc, r, "metta:get-state#1", "rc_metta_get_state", "a state of the programs (rc_metta_effects.h)",
                         (const Atom *const *)argv, 1u, 1u, out);
    }
    if (!strcmp(name, "change-state!") && arity == 2u && argv[0]->kind == ATOM_SYMBOL && fc_state(fc, atom_name_cstr(argv[0])) >= 0)
        return fc_effect(fc, r, "metta:change-state!#2", "rc_metta_change_state", "a state of the programs (rc_metta_effects.h)",
                         (const Atom *const *)argv, 2u, 1u, out);
    /* a space's first use asks its first atoms (metta:space-init) */
    if ((!strcmp(name, "add-atom") || !strcmp(name, "remove-atom")) && arity == 2u && argv[0]->kind == ATOM_SYMBOL &&
        fc_space(fc, atom_name_cstr(argv[0]))) {
        FnDefV1 *init = fc_def(fc, "metta:space-init", 1u);
        if (init) fc_queue(fc, init);
    }
    if (!strcmp(name, "collapse") && arity == 1u && fc_head_is(argv[0], "match", 4u) &&
        argv[0]->expr.elems[1]->kind == ATOM_SYMBOL && fc_space(fc, atom_name_cstr((Atom *)argv[0]->expr.elems[1]))) {
        FnDefV1 *init = fc_def(fc, "metta:space-init", 1u);
        if (init) fc_queue(fc, init);
    }
    if (!strcmp(name, "add-atom") && arity == 2u && argv[0]->kind == ATOM_SYMBOL && fc_space(fc, atom_name_cstr(argv[0])))
        return fc_effect(fc, r, "metta:space-add#2", "rc_metta_space_add", "a space of the programs (rc_metta_effects.h)",
                         (const Atom *const *)argv, 2u, 3u, out);
    if (!strcmp(name, "remove-atom") && arity == 2u && argv[0]->kind == ATOM_SYMBOL && fc_space(fc, atom_name_cstr(argv[0])))
        return fc_effect(fc, r, "metta:space-remove#2", "rc_metta_space_remove", "a space of the programs (rc_metta_effects.h)",
                         (const Atom *const *)argv, 2u, 3u, out);
    if (!strcmp(name, "collapse") && arity == 1u && fc_head_is(argv[0], "match", 4u)) {
        const Atom *q = argv[0], *sp = q->expr.elems[1];
        if (sp->kind == ATOM_SYMBOL && !strcmp(atom_name_cstr((Atom *)sp), "&self"))
            return fc_facts(fc, r, q->expr.elems[2], q->expr.elems[3], out);
        if (sp->kind == ATOM_SYMBOL && fc_space(fc, atom_name_cstr((Atom *)sp))) {
            /* the pattern and the template as data, each variable not bound before a placeholder */
            size_t nv = fc_count_vars(q->expr.elems[2]) + fc_count_vars(q->expr.elems[3]) + 1u, nn = 0;
            const char **names = arena_alloc(&fc->arena, nv * sizeof *names);
            const Atom *es[3] = {sp, fc_placeholders(fc, r, q->expr.elems[2], names, &nn),
                                 fc_placeholders(fc, r, q->expr.elems[3], names, &nn)};
            return fc_effect(fc, r, "metta:space-match#3", "rc_metta_space_match", "a space of the programs (rc_metta_effects.h)",
                             es, 3u, 7u, out);
        }
    }
    if (!strcmp(name, "collapse") && arity == 1u && argv[0]->kind == ATOM_EXPR && argv[0]->expr.len == 2u &&
        argv[0]->expr.elems[0]->kind == ATOM_SYMBOL && !strncmp(atom_name_cstr(argv[0]->expr.elems[0]), "gslt:entry:", 11u) &&
        fc_head_is(argv[0]->expr.elems[1], "quote", 2u)) {
        /* the module's entry run nested: ((gslt:result:ENTRY VALUE)), or () */
        const char *entry = atom_name_cstr(argv[0]->expr.elems[0]) + 11u;
        const Atom *es[2] = {atom_string(&fc->arena, entry), argv[0]->expr.elems[1]->expr.elems[1]};
        return fc_effect(fc, r, "metta:nested-entry#2", "rc_metta_nested_entry", "the module's entry run in a heap of its own (rc_metta_effects.h)",
                         es, 2u, 3u, out);
    }
    bool native_ns = !strncmp(name, "__cetta_lib_", 12u);
    for (size_t i = 0; !native_ns && i < g_rulec_native_namespace_count; i++)
        if (!strncmp(name, g_rulec_native_namespaces[i], strlen(g_rulec_native_namespaces[i])) && !fc_def(fc, name, arity))
            native_ns = true;
    if (native_ns && arity <= 3u) {
        static const char *const nj[4] = {"metta:native-library#1", "metta:native-library#2", "metta:native-library#3", "metta:native-library#4"};
        static const char *const nc[4] = {"rc_metta_native_library_0", "rc_metta_native_library_1", "rc_metta_native_library_2", "rc_metta_native_library_3"};
        const Atom *es[4] = {h, arity > 0 ? argv[0] : NULL, arity > 1 ? argv[1] : NULL, arity > 2 ? argv[2] : NULL};
        return fc_effect(fc, r, nj[arity], nc[arity], "a native operation of CeTTa's libraries (rc_metta_effects.h)",
                         es, arity + 1u, 1u, out);
    }
    /* forms this reading has none of, and operations the PeTTa lane's evaluator owns (not its grounded
     * dispatch) that no table here holds: refused, never data */
    static const char *const refused[] = {"collapse", "superpose", "match", "add-atom", "remove-atom", "bind!",
                                          "new-state", "get-state", "change-state!", "new-space", "import!", "unify",
                                          "chain", "eval", "function", "return", "sealed",
                                          "foldl-atom", "map-atom", "filter-atom", "foldl", "maplist", "append",
                                          "length", "reverse", "member", "first", "last", "concat", "decons",
                                          "sort", "msort", "min-atom", "max-atom", "id", "progn", "prog1", "foldall",
                                          "intersection-atom", "exclude-item", "list_to_set", "reduce",
                                          "xor", "implies", "=?", "=", "=alpha"};
    for (size_t i = 0; i < sizeof refused / sizeof *refused; i++)
        if (!strcmp(name, refused[i])) return fc_refuse(fc, "it asks %s, which a module of rules has no reading of", name);
    FnDefV1 *d = fc_def(fc, name, arity);
    bool bad = false;
    const char *op = NULL;
    const char *jname = d ? d->jname : fc_op(fc, name, arity, &bad);
    const char *libop = NULL;
    if (!jname && !bad) jname = fc_library(fc, name, arity, &libop, &bad);
    if (bad) return FC_ERR;
    (void)op;
    /* another grounded operation of the PeTTa lane: asked by its name (CeTTa's grounded dispatch) */
    const char *grounded = NULL;
    if (!jname && arity <= 3u && (symbol_flags(g_symbols, atom_symbol_current_id(h)) & CETTA_SYMBOL_FLAG_CORE_GROUNDED_OP)) {
        static const char *const gj[4] = {"metta:grounded#1", "metta:grounded#2", "metta:grounded#3", "metta:grounded#4"};
        static const char *const gc[4] = {"rc_metta_grounded_0", "rc_metta_grounded_1", "rc_metta_grounded_2", "rc_metta_grounded_3"};
        if (!fc_block(fc, gj[arity], arity + 1u, gc[arity], "a grounded operation of the PeTTa lane by its name (rc_metta_ops.h)")) return FC_ERR;
        jname = gj[arity];
        grounded = name;
    }
    /* a function of a host's namespace: the host's block */
    if (!jname && !d && fc_host_namespace(name, arity)) {
        char *cfn = fc_host_cfn(name, arity), *hj = str_printf("host:%s#%zu", name, arity);
        if (!cfn || !hj) { free(cfn); free(hj); return FC_ERR; }
        /* the block's C name lives as long as the compilation: kept in the arena */
        char *kept = arena_alloc(&fc->arena, strlen(cfn) + 1u);
        memcpy(kept, cfn, strlen(cfn) + 1u);
        free(cfn);
        int st = fc_effect(fc, r, hj, kept, "an operation of the host (its namespace is the host's)",
                           (const Atom *const *)argv, arity, 0u, out);
        free(hj);
        return st;
    }
    /* a function of a program's namespace that no program defines (a name alone, of no arguments,
     * is a marker the PeTTa lane leaves as it is: data) */
    if (!jname && arity > 0u && !fc_is_pattern_ctor(fc, name, arity)) {
        const char *colon = strchr(name, ':');
        for (size_t i = 0; colon && i < fc->ndefs; i++)
            if (!strncmp(fc->defs[i].name, name, (size_t)(colon - name) + 1u))
                return fc_refuse(fc, "it calls %s, which no program defines", name);
    }
    if (jname) {
        if (d) fc_queue(fc, d);
        size_t n = arity + (libop || grounded ? 1u : 0u);
        char **args = calloc(n ? n : 1u, sizeof *args);
        if (!args) return FC_ERR;
        char jcopy[128];
        snprintf(jcopy, sizeof jcopy, "%s", jname);
        int s = FC_OK;
        size_t at = 0;
        if (libop) {
            char *lit = str_printf("\"%s\"", libop);
            if (!lit || !fc_declare(fc, lit, NAME_STRING, 0)) { free(lit); free(args); return FC_ERR; }
            RBufV1 lb = {0};
            fc_app(&lb, lit, NULL, 0);
            free(lit);
            args[at++] = (char *)lb.bytes;
        } else if (grounded) {
            if (!fc_declare(fc, grounded, NAME_SYMBOL, 0)) { free(args); return FC_ERR; }
            RBufV1 lb = {0};
            fc_app(&lb, grounded, NULL, 0);
            args[at++] = (char *)lb.bytes;
        }
        s = fc_args(fc, r, (const Atom *const *)argv, arity, args + at);
        if (s == FC_OK && !fc_call(fc, r, jcopy, args, n, out)) s = FC_ERR;
        if (s == FC_OK) fc_free_args(args, n);
        else if (libop || grounded) free(args[0]);
        free(args);
        return s;
    }
    /* an expression of another head: data, its arguments evaluated */
    char *ctor = str_printf("(%s %zu)", name, arity);
    if (!ctor || !fc_declare(fc, ctor, NAME_EXPRESSION, arity)) { free(ctor); return FC_ERR; }
    char **args = calloc(arity ? arity : 1u, sizeof *args);
    int s = args ? fc_args(fc, r, (const Atom *const *)argv, arity, args) : FC_ERR;
    if (s == FC_OK) { fc_app(out, ctor, args, arity); fc_free_args(args, arity); }
    free(args);
    free(ctor);
    return s;
}

/* ---- functions and capabilities ---- */

static bool fc_compile_def(FnCV1 *fc, FnDefV1 *d) {
    fc->where = d->jname;
    if (!fc_declare(fc, d->jname, NAME_JUDGMENT, d->arity)) return false;
    for (size_t q = 0; q < d->n; q++) {
        const Atom *head = d->heads[q];
        FnRuleV1 r = {0};
        FnNamesV1 newvars = {0};
        RBufV1 lhs = {0}, rhs = {0};
        char **args = calloc(d->arity ? d->arity : 1u, sizeof *args);
        int s = args ? FC_OK : FC_ERR;
        /* the arguments' patterns; one rulec does not read is a variable matched after */
        const Atom **later = calloc(d->arity ? d->arity : 1u, sizeof *later);
        char **latervar = calloc(d->arity ? d->arity : 1u, sizeof *latervar);
        for (size_t a = 0; a < d->arity && s == FC_OK; a++) {
            const Atom *p = head->expr.elems[a + 1u];
            RBufV1 b = {0};
            if (fc_native_pattern(p)) {
                g_fc_lhs = true;
                s = fc_bind_pattern(fc, &r, p, &b, &newvars);
                g_fc_lhs = false;
            } else {
                latervar[a] = fc_fresh(fc, &r, "a");
                later[a] = p;
                if (latervar[a]) fc_fvar(&b, latervar[a]);
                else s = FC_ERR;
            }
            args[a] = (char *)b.bytes;
        }
        for (size_t a = 0; a < d->arity && s == FC_OK; a++) {
            if (!later[a]) continue;
            RBufV1 v = {0};
            fc_fvar(&v, latervar[a]);
            s = fc_match(fc, &r, later[a], (char *)v.bytes);
            free(v.bytes);
        }
        if (s == FC_OK) {
            fc_app(&lhs, d->jname, args, d->arity);
            s = fc_expr(fc, &r, d->bodies[q], &rhs);
        }
        if (s == FC_OK) fc_rule(fc, &r, d->jname, (char *)lhs.bytes, (char *)rhs.bytes);
        if (args) { fc_free_args(args, d->arity); free(args); }
        if (latervar) { fc_free_args(latervar, d->arity); free(latervar); }
        free(later);
        free(lhs.bytes);
        free(rhs.bytes);
        free(newvars.items);
        fr_free(&r);
        if (s == FC_ERR) return false;
    }
    return true;
}

/* the capability's judgment REL:BITS(inputs) ~> F(inputs), its realization (let ?x (F ?a0 ..)
 * (quote (REL ?a0 .. ?x))) */
static bool fc_compile_capability(FnCV1 *fc, const char *jname, const char *function, size_t inputs) {
    FnDefV1 *d = fc_def(fc, function, inputs);
    if (!d) return rulec_error(fc->error, fc->error_size,
                               "rulec-direct: the capability %s is realized by %s#%zu, which the functions do not define",
                               jname, function, inputs);
    fc_queue(fc, d);
    FnRuleV1 r = {0};
    char **args = calloc(inputs ? inputs : 1u, sizeof *args);
    for (size_t i = 0; i < inputs; i++) {
        char name[32];
        snprintf(name, sizeof name, "%%i%zu", i);
        RBufV1 v = {0};
        fc_fvar(&v, name);
        args[i] = (char *)v.bytes;
        fr_add_var(&r, name);
    }
    RBufV1 lhs = {0}, rhs = {0};
    fc_app(&lhs, jname, args, inputs);
    bool ok = fc_call(fc, &r, d->jname, args, inputs, &rhs);
    if (ok) fc_rule(fc, &r, jname, (char *)lhs.bytes, (char *)rhs.bytes);
    fc_free_args(args, inputs);
    free(args);
    free(lhs.bytes);
    free(rhs.bytes);
    fr_free(&r);
    return ok;
}

/* every function queued, compiled */
static bool fc_drain(FnCV1 *fc) {
    while (fc->done < fc->nqueue)
        if (!fc_compile_def(fc, &fc->defs[fc->queue[fc->done++]])) return false;
    return !fc->rows.nomem || rulec_error(fc->error, fc->error_size, "rulec-direct: out of memory");
}

static bool rule_of_mode(const DirectRuleV1 *rule, const DirectBindingModeV1 *m) {
    const Atom *h = rule->head;
    return (size_t)h->expr.len - 1u == m->arity && strcmp(atom_name_cstr(h->expr.elems[0]), m->relation) == 0;
}

bool cetta_gslt_render_rulec_v1(
    const DirectRulesV1 *rules, const DirectBindingModesV1 *modes,
    const DirectOperatorsV1 *operators,
    const char *const *entry_modes, size_t entry_mode_count,
    const char *admitted_entry,
    const char *source_digest,
    uint8_t **wire_out, size_t *wire_len,
    uint8_t **bindings_out, size_t *bindings_len,
    char *error, size_t error_size) {
    DirectOperatorsV1 heads = {0}, capabilities = {0}, queried = {0};
    NamesV1 names = {0};
    ExtCapsV1 ext_caps = {0};
    RBufV1 rows = {0}, wire = {0}, bind = {0};
    char *admitted = NULL, *admitted_sort = NULL;
    FnCV1 fc = {.names = &names, .error = error, .error_size = error_size};
    bool functions = g_rulec_function_path_count > 0;
    bool ok = false;
    *wire_out = *bindings_out = NULL;
    *wire_len = *bindings_len = 0;
    for (size_t i = 0; i < rules->len; i++) {
        const Atom *h = rules->items[i].head;
        const char *name = atom_name_cstr(h->expr.elems[0]);
        if (!push_operator(&heads, name, (size_t)h->expr.len - 1u)) goto nomem;
        if (strcmp(name, "oslf-external-relation-decl-v1") == 0 && h->expr.len == 3u &&
            h->expr.elems[1]->kind == ATOM_SYMBOL && h->expr.elems[2]->kind == ATOM_GROUNDED &&
            h->expr.elems[2]->ground.gkind == GV_INT && h->expr.elems[2]->ground.ival > 0 &&
            !push_operator(&capabilities, atom_name_cstr(h->expr.elems[1]), (size_t)h->expr.elems[2]->ground.ival))
            goto nomem;
    }
    bool used_same = false;
    ReadingV1 x = {.rules = rules, .modes = modes, .heads = &heads, .capabilities = &capabilities,
                   .moded_caps = modes->capabilities, .queried = &queried, .names = &names,
                   .ext_caps = &ext_caps, .used_same = &used_same, .functions = functions,
                   .error = error, .error_size = error_size};
    if (functions && !fc_load(&fc)) goto done;
    /* the constructors: every operator of the composition, every atom of the rules read */
    for (size_t i = 0; i < operators->len; i++) {
        char *n = str_printf("(%s %zu)", operators->items[i].name, operators->items[i].arity);
        if (!n || !names_add(&names, n, NAME_EXPRESSION, "Term", operators->items[i].arity, error, error_size)) goto done;
    }
    /* the constructors standing for the other integers, strings, symbols and expressions, and the
     * empty expression's literal () */
    static const char *const others[] = {"other integer", "other string", "other symbol", "other expression", "()"};
    for (size_t i = 0; i < 5u; i++) {
        char *n = str_printf("%s", others[i]);
        if (!n || !names_add(&names, n, NAME_OTHER, "Term", 0u, error, error_size)) goto done;
    }
    {
        char *n = str_printf("yes");
        if (!n || !names_add(&names, n, NAME_YES, "Unit", 0u, error, error_size)) goto done;
    }
    for (size_t i = 0; i < modes->len; i++) {
        if (!modes->items[i].selected) continue;
        const DirectBindingModeV1 *m = &modes->items[i];
        char *n = mode_name(m);
        if (!n) goto nomem;
        char sb[512];
        const char *sort = mode_sort(m, n, sb, sizeof sb);
        size_t ins = m->arity - mode_outputs(m);
        if (mode_outputs(m) > 1u) {
            char *t = str_printf("%s", sb);
            if (!t || !names_add(&names, t, NAME_ANSWER, sort, mode_outputs(m), error, error_size)) { free(n); goto done; }
        }
        if (!names_add(&names, n, NAME_JUDGMENT, sort, ins, error, error_size)) goto done;
        for (size_t r = 0; r < rules->len; r++) {
            if (!rule_of_mode(&rules->items[r], m)) continue;
            if (!collect_ctors(&names, rules->items[r].head, error, error_size)) goto done;
            const Atom *body = rules->items[r].body;
            for (CettaExprIndex g = 1; g < body->expr.len; g++)
                for (CettaExprIndex a = 1; a < body->expr.elems[g]->expr.len; a++)
                    if (!collect_ctors(&names, body->expr.elems[g]->expr.elems[a], error, error_size)) goto done;
        }
    }
    /* the admitted entry: a judgment of the language and the entry's one input, of the entry's sort */
    if (admitted_entry) {
        long e = names_find(&names, admitted_entry);
        if (e < 0 || names.items[e].kind != NAME_JUDGMENT || names.items[e].arity != 1u) {
            rulec_error(error, error_size, "rulec-direct: the admitted entry %s is no entry mode of one input", admitted_entry);
            goto done;
        }
        admitted = str_printf("gslt:admitted-entry:%s", admitted_entry);
        admitted_sort = str_printf("%s", names.items[e].sort);
        char *n = str_printf("%s", admitted ? admitted : "");
        if (!admitted || !admitted_sort || !n || !names_add(&names, n, NAME_JUDGMENT, admitted_sort, 2u, error, error_size))
            goto done;
    }
    /* langdef's source list: (cons (cp N) ...) ending in the symbol nil */
    bool source = names_find(&names, "(cons 2)") >= 0 && names_find(&names, "(cp 1)") >= 0;
    if (source) {
        char *n = str_printf("nil");
        if (!n || !names_add(&names, n, NAME_SYMBOL, "Term", 0u, error, error_size)) goto done;
    }
    /* the rules */
    size_t nrules = 0;
    for (size_t i = 0; i < modes->len; i++) {
        if (!modes->items[i].selected) continue;
        for (size_t r = 0; r < rules->len; r++) {
            if (!rule_of_mode(&rules->items[r], &modes->items[i])) continue;
            if (!read_rule(&x, &rules->items[r], r, &modes->items[i], &rows)) goto done;
            nrules++;
        }
    }
    /* the capabilities realized by functions, compiled from the functions: each whose functions all
     * have a reading here (tried first on its own); any other stays the host's external C, named */
    if (functions) {
        for (size_t i = 0; i < ext_caps.len; i++) {
            ExtCapV1 *ec = &ext_caps.items[i];
            if (!ec->function) continue;
            size_t inputs = 0;
            for (size_t a = 0; a < ec->arity; a++) inputs += ec->bits[a] == '1';
            char why[1024] = "";
            NamesV1 trial_names;
            if (!names_copy(&trial_names, &names)) goto nomem;
            /* its own names, its helpers numbered after the module's */
            FnCV1 trial = {.names = &trial_names, .helpers = fc.helpers, .error = why, .error_size = sizeof why};
            bool readable = fc_load(&trial) && fc_compile_capability(&trial, ec->name, ec->function, inputs) &&
                            fc_drain(&trial);
            fc_free(&trial);
            names_free(&trial_names);
            if (!readable) {
                fprintf(stderr, "rulec-direct: %s stays the host's (%s): %s\n", ec->name, ec->c_fn, why);
                ec->function = NULL;
                continue;
            }
            if (!fc_compile_capability(&fc, ec->name, ec->function, inputs) || !fc_drain(&fc)) goto done;
        }
        /* the functions the host calls by their judgments */
        for (size_t i = 0; i < g_rulec_function_entry_count; i++) {
            const char *entry = g_rulec_function_entries[i];
            const char *hash = strrchr(entry, '#');
            FnDefV1 *d = NULL;
            if (hash) {
                char *name = str_printf("%.*s", (int)(hash - entry), entry);
                d = name ? fc_def(&fc, name, (size_t)strtoul(hash + 1, NULL, 10)) : NULL;
                free(name);
            }
            if (!d) {
                rulec_error(error, error_size, "rulec-direct: the function entry %s is no function of the programs", entry);
                goto done;
            }
            fc_queue(&fc, d);
            if (!fc_drain(&fc)) goto done;
        }
        if (fc.rows.len) rb_put(&rows, (const char *)fc.rows.bytes, fc.rows.len);
        nrules += fc.nrules;
        if (fc.used_same) used_same = true;
    }
    if (admitted) {
        rb_puts(&rows, "(ScopedRewriteRuleV1 ");
        rb_wire_string(&rows, admitted, strlen(admitted));
        rb_puts(&rows, " (LCons (TypeBinding \"language\" (TBase \"Term\")) (LCons (TypeBinding \"input\" (TBase \"Term\")) "
                       "(LCons (TypeBinding \"answer\" (TBase ");
        rb_wire_string(&rows, admitted_sort, strlen(admitted_sort));
        rb_puts(&rows, ")) LNil))) (LCons (Congruence (PApp ");
        rb_wire_string(&rows, admitted_entry, strlen(admitted_entry));
        rb_puts(&rows, " (LCons (FVar \"input\") LNil)) (FVar \"answer\")) LNil) (PApp ");
        rb_wire_string(&rows, admitted, strlen(admitted));
        rb_puts(&rows, " (LCons (FVar \"language\") (LCons (FVar \"input\") LNil))) (FVar \"answer\") RuleBindingNone)\n");
        nrules++;
    }
    /* the wire: module, sorts, constructors, rules */
    rb_puts(&wire, "; GSLT relations read as a rule module of rulec (native/gslt_rulec_direct_v1.c)\n");
    rb_printf(&wire, "; source-composition-sha256 %s\n", source_digest);
    for (size_t e = 0; e < entry_mode_count; e++) rb_printf(&wire, "; entry %s\n", entry_modes[e]);
    rb_puts(&wire, "(wire-module \"gslt\" \"direct\")\n");
    size_t ntypes = 0, nterms = 0;
    rb_puts(&wire, "(TypeDecl \"Term\" CarrierAst)\n(TypeDecl \"Unit\" CarrierAst)\n");
    ntypes += 2;
    for (size_t i = 0; i < names.len; i++)
        if (names.items[i].kind == NAME_ANSWER) {
            rb_puts(&wire, "(TypeDecl ");
            rb_wire_string(&wire, names.items[i].sort, strlen(names.items[i].sort));
            rb_puts(&wire, " CarrierAst)\n");
            ntypes++;
        }
    for (size_t i = 0; i < names.len; i++) {
        const NameV1 *n = &names.items[i];
        rb_puts(&wire, "(GrammarRuleV2 ");
        rb_wire_string(&wire, n->name, strlen(n->name));
        rb_puts(&wire, " ");
        rb_wire_string(&wire, n->sort, strlen(n->sort));
        rb_puts(&wire, " ");
        for (size_t a = 0; a < n->arity; a++) rb_printf(&wire, "(LCons (TermSimple \"x%zu\" (TBase \"Term\")) ", a);
        rb_puts(&wire, "LNil");
        for (size_t a = 0; a < n->arity; a++) rb_puts(&wire, ")");
        rb_puts(&wire, " LNil EvalNone AlgebraNone)\n");
        nterms++;
    }
    for (size_t i = 0; i < names.len; i++)
        if (names.items[i].kind == NAME_JUDGMENT) {
            rb_puts(&wire, "(Judgment ");
            rb_wire_string(&wire, names.items[i].name, strlen(names.items[i].name));
            rb_puts(&wire, ")\n");
        }
    /* the entries: the judgments the host calls by name (the entry modes, the admitted entry, the
     * function entries, a state's and a space's first values); no other is called from outside */
    {
        size_t nent = entry_mode_count + g_rulec_function_entry_count + 3u;
        const char **ent = calloc(nent, sizeof *ent);
        if (!ent) { rulec_error(error, error_size, "rulec-direct: out of memory"); goto done; }
        size_t k = 0;
        for (size_t e = 0; e < entry_mode_count; e++) ent[k++] = entry_modes[e];
        if (admitted) ent[k++] = admitted;
        for (size_t e = 0; e < g_rulec_function_entry_count; e++) ent[k++] = g_rulec_function_entries[e];
        ent[k++] = "metta:state-init#1";
        ent[k++] = "metta:space-init#1";
        for (size_t e = 0; e < k; e++) {
            long at = names_find(&names, ent[e]);
            if (at < 0 || names.items[at].kind != NAME_JUDGMENT) continue;
            bool seen = false;
            for (size_t f = 0; f < e && !seen; f++) seen = !strcmp(ent[f], ent[e]);
            if (seen) continue;
            rb_puts(&wire, "(Entry ");
            rb_wire_string(&wire, ent[e], strlen(ent[e]));
            rb_puts(&wire, ")\n");
        }
        free(ent);
    }
    if (rows.len) rb_put(&wire, (const char *)rows.bytes, rows.len);
    rb_printf(&wire, "(wire-end %zu %zu 0 %zu)\n", ntypes, nterms, nrules);
    /* the binding table */
    rb_puts(&bind, "; GSLT terms and ground relations in C (native/gslt_rulec_direct_v1.c)\n");
    rb_puts(&bind, "(rep \"Term\" atoms \"other integer\" \"other string\" \"other symbol\" \"other expression\" \"()\")\n");
    if (source) rb_puts(&bind, "(atoms-source \"Term\" \"(cons 2)\" \"(cp 1)\" \"nil\")\n");
    if (used_same)
        rb_puts(&bind, "(test \"equal\" \"" SAME_RELATION "\" (term-equal) \"trusted\" "
                       "\"a variable met again in a pattern: the two occurrences are the same atom\")\n");
    for (size_t i = 0; i < queried.len; i++) {
        const GroundRelationV1 *gr = ground_relation(queried.items[i].name, queried.items[i].arity);
        rb_printf(&bind, "(test \"%s\" \"%s\" (%s) \"trusted\" ", gr->name, gr->name, gr->component);
        rb_wire_string(&bind, gr->why, strlen(gr->why));
        rb_puts(&bind, ")\n");
    }
    if (fc.used_ctor)
        rb_puts(&bind, "(test \"ctor-different\" \"%ctor-different\" (ctor-different) \"trusted\" "
                       "\"a first-match dispatch's default: the value has none of the constructors of the patterns before it\")\n");
    for (size_t i = 0; i < fc.nblocks; i++) {
        rb_puts(&bind, "(block ");
        rb_wire_string(&bind, fc.blocks[i].judgment, strlen(fc.blocks[i].judgment));
        rb_puts(&bind, " ");
        rb_wire_string(&bind, fc.blocks[i].judgment, strlen(fc.blocks[i].judgment));
        rb_puts(&bind, " ");
        rb_wire_string(&bind, fc.blocks[i].cfn, strlen(fc.blocks[i].cfn));
        rb_puts(&bind, " \"trusted\" ");
        rb_wire_string(&bind, fc.blocks[i].why, strlen(fc.blocks[i].why));
        rb_puts(&bind, ")\n");
    }
    /* the blocks that are the atoms representation's data operations (rc_metta_ops.h): rulec evaluates their
     * calls on ground arguments, as they would run */
    static const struct { const char *cfn, *operation; } folds[] = {
        {"rc_metta_expr_1", "(expression)"}, {"rc_metta_expr_2", "(expression)"}, {"rc_metta_expr_3", "(expression)"},
        {"rc_metta_expr_4", "(expression)"}, {"rc_metta_expr_5", "(expression)"}, {"rc_metta_expr_6", "(expression)"},
        {"rc_metta_union_atom", "(append)"}, {"rc_metta_cons_atom", "(cons)"},
        {"rc_metta_true", "(boolean true)"}, {"rc_metta_false", "(boolean false)"}};
    for (size_t i = 0; i < fc.nblocks; i++)
        for (size_t f = 0; f < sizeof folds / sizeof folds[0]; f++) {
            if (strcmp(fc.blocks[i].cfn, folds[f].cfn)) continue;
            rb_puts(&bind, "(fold ");
            rb_wire_string(&bind, fc.blocks[i].judgment, strlen(fc.blocks[i].judgment));
            rb_puts(&bind, " ");
            rb_wire_string(&bind, fc.blocks[i].judgment, strlen(fc.blocks[i].judgment));
            rb_printf(&bind, " %s \"trusted\" \"the atoms representation's operation, which the block runs (rc_metta_ops.h)\")\n", folds[f].operation);
        }
    /* a capability compiled from its functions is a region: they are pure (nothing they reach keeps a
     * term they are given), so what a call allocates and its value does not reach is garbage when it
     * returns */
    for (size_t i = 0; i < ext_caps.len; i++) {
        const ExtCapV1 *ec = &ext_caps.items[i];
        if (!ec->function) continue;
        rb_puts(&bind, "(region ");
        rb_wire_string(&bind, ec->name, strlen(ec->name));
        rb_puts(&bind, " ");
        rb_wire_string(&bind, ec->name, strlen(ec->name));
        rb_puts(&bind, " \"trusted\" \"a capability compiled from MeTTa functions, which are pure: what its call allocates "
                       "and its value does not reach is garbage when it returns\")\n");
    }
    for (size_t i = 0; i < ext_caps.len; i++) {
        const ExtCapV1 *ec = &ext_caps.items[i];
        if (ec->function) continue;
        char *why = str_printf("moded external capability %s/%zu (%s)", ec->rel, ec->arity, ec->bits);
        if (!why) goto nomem;
        rb_puts(&bind, "(block ");
        rb_wire_string(&bind, ec->name, strlen(ec->name));
        rb_puts(&bind, " ");
        rb_wire_string(&bind, ec->name, strlen(ec->name));
        rb_puts(&bind, " ");
        rb_wire_string(&bind, ec->c_fn, strlen(ec->c_fn));
        rb_puts(&bind, " \"trusted\" ");
        rb_wire_string(&bind, why, strlen(why));
        free(why);
        rb_puts(&bind, ")\n");
    }
    if (wire.nomem || bind.nomem || rows.nomem) goto nomem;
    *wire_out = wire.bytes;
    *wire_len = wire.len;
    *bindings_out = bind.bytes;
    *bindings_len = bind.len;
    wire.bytes = bind.bytes = NULL;
    ok = true;
    goto done;
nomem:
    rulec_error(error, error_size, "rulec-direct: out of memory");
done:
    fc_free(&fc);
    free(admitted);
    free(admitted_sort);
    free(heads.items);
    free(capabilities.items);
    free(queried.items);
    ext_caps_free(&ext_caps);
    names_free(&names);
    free(rows.bytes);
    free(wire.bytes);
    free(bind.bytes);
    return ok;
}

/* ---- rulec ------------------------------------------------------------------
 * The compiler of tools/rulec/compiler, linked in (its one global name is
 * rulec_main; it runs once per process).  It reads the wire and the binding
 * table as files and writes the C file, the decision DAGs and the census. */

int rulec_main(int argc, char **argv);

static char *g_rulec_output;
static char *g_rulec_safepoint;

void cetta_gslt_rulec_set_output_v1(const char *c_path) {
    free(g_rulec_output);
    g_rulec_output = c_path ? str_printf("%s", c_path) : NULL;
}

void cetta_gslt_rulec_set_safepoint_v1(const char *safepoint) {
    free(g_rulec_safepoint);
    g_rulec_safepoint = safepoint ? str_printf("%s", safepoint) : NULL;
}

static bool write_file(const char *path, const uint8_t *bytes, size_t n, char *error, size_t error_size) {
    FILE *f = fopen(path, "wb");
    if (!f) return rulec_error(error, error_size, "rulec-direct: cannot write %s", path);
    bool ok = fwrite(bytes, 1, n, f) == n;
    ok = fclose(f) == 0 && ok;
    return ok || rulec_error(error, error_size, "rulec-direct: cannot write %s", path);
}

static bool read_file(const char *path, uint8_t **out, size_t *n, char *error, size_t error_size) {
    FILE *f = fopen(path, "rb");
    if (!f) return rulec_error(error, error_size, "rulec-direct: cannot read %s", path);
    size_t cap = 1u << 20, len = 0;
    uint8_t *b = malloc(cap);
    for (size_t got; b && (got = fread(b + len, 1, cap - len, f)) > 0;) {
        len += got;
        if (len == cap) {
            uint8_t *grown = realloc(b, cap * 2u);
            if (!grown) { free(b); b = NULL; break; }
            b = grown;
            cap *= 2u;
        }
    }
    fclose(f);
    if (!b) return rulec_error(error, error_size, "rulec-direct: out of memory");
    *out = b;
    *n = len;
    return true;
}

bool cetta_gslt_rulec_compile_v1(
    const uint8_t *wire, size_t wire_len,
    const uint8_t *bindings, size_t bindings_len,
    const char *source_digest,
    uint8_t **c_out, size_t *c_len,
    char *error, size_t error_size) {
    *c_out = NULL;
    *c_len = 0;
    if (!g_rulec_output) return rulec_error(error, error_size, "rulec-direct: the C target needs its output path");
    const char *base = g_rulec_output;
    char *wire_path = str_printf("%s.wire", base), *bind_path = str_printf("%s.bindings", base),
         *dag_path = str_printf("%s.dag", base), *census_path = str_printf("%s.census", base),
         *c_path = str_printf("%s.c.tmp", base), *digest = str_printf("%s", source_digest);
    bool ok = false;
    if (!wire_path || !bind_path || !dag_path || !census_path || !c_path || !digest) {
        rulec_error(error, error_size, "rulec-direct: out of memory");
        goto done;
    }
    if (!write_file(wire_path, wire, wire_len, error, error_size) ||
        !write_file(bind_path, bindings, bindings_len, error, error_size))
        goto done;
    char *argv[20];
    int argc = 0;
    argv[argc++] = "rulec";
    argv[argc++] = wire_path;
    argv[argc++] = "--bindings";
    argv[argc++] = bind_path;
    argv[argc++] = "--dag";
    argv[argc++] = dag_path;
    argv[argc++] = "--census";
    argv[argc++] = census_path;
    argv[argc++] = "--include-rt";
    argv[argc++] = "native/rule_runtime/rc_rt.h";
    argv[argc++] = "--component-prefix";
    argv[argc++] = "native/rule_components/";
    argv[argc++] = "--source-digest";
    argv[argc++] = digest;
    if (g_rulec_safepoint) {
        argv[argc++] = "--safepoint";
        argv[argc++] = g_rulec_safepoint;
    }
    argv[argc++] = "--emit";
    argv[argc++] = c_path;
    argv[argc] = NULL;
    int status = rulec_main(argc, argv);
    if (status != 0) {
        rulec_error(error, error_size, "rulec-direct: rulec refused the module (%s; its reasons are above)", wire_path);
        goto done;
    }
    ok = read_file(c_path, c_out, c_len, error, error_size);
    remove(c_path);
done:
    free(wire_path); free(bind_path); free(dag_path); free(census_path); free(c_path); free(digest);
    return ok;
}
