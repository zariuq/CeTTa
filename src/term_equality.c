#include "term_equality.h"

#include <math.h>
#include <stdlib.h>
#include <string.h>

/* The dialect whose rules decide a pair of leaves. */
typedef enum { EQ_HE, EQ_PETTA, EQ_TCALC } EqDialect;

/* ── The key (term_equality.h) ─────────────────────────────────────────── */

uint64_t cetta_term_key_grounded(const Atom *atom) {
    switch (atom->ground.gkind) {
    case GV_INT:
    case GV_FLOAT:
    case GV_BIGINT:
    case GV_RATIONAL:
        return cetta_term_key_number(cetta_number_value_double(atom));
    case GV_BOOL:
        return CETTA_TERM_KEY_BOOL ^ (atom->ground.bval ? 1u : 0u);
    case GV_STRING:
        return cetta_term_key_bytes(atom->ground.sval, atom_string_len(atom));
    case GV_INTERNAL_TAG:
        return CETTA_TERM_KEY_TAG ^ ((uint64_t)atom->ground.ival * UINT64_C(0x9e3779b97f4a7c15));
    default:
        return CETTA_TERM_KEY_OPAQUE ^ (uint64_t)atom->ground.gkind;
    }
}

static bool eq_key_atom(const Atom *atom, uint64_t *key) {
    if (!atom || !key)
        return false;
    *key = cetta_term_key_of_atom(atom);
    return true;
}

static uint64_t eq_key_id_at(const TermUniverse *universe, AtomId id,
                             uint32_t depth) {
    if (depth >= CETTA_TERM_KEY_DEPTH)
        return CETTA_TERM_KEY_DEEP;
    const CettaTermHdr *hdr = tu_hdr(universe, id);
    if (!hdr) {
        /* A term kept as its image: keyed as the atom it is. */
        const Atom *atom = term_universe_peek_atom(universe, id);
        return atom ? cetta_term_key_of_atom_at(atom, depth) : CETTA_TERM_KEY_DEEP;
    }
    switch ((AtomKind)hdr->tag) {
    case ATOM_SYMBOL:
        return cetta_term_key_symbol(hdr->sym_or_head);
    case ATOM_VAR:
        return CETTA_TERM_KEY_VARIABLE;
    case ATOM_GROUNDED:
        switch ((GroundedKind)hdr->subtag) {
        case GV_INT:
            return cetta_term_key_number((double)tu_int(universe, id));
        case GV_FLOAT:
            return cetta_term_key_number(tu_float(universe, id));
        case GV_BOOL:
            return CETTA_TERM_KEY_BOOL ^ (tu_bool(universe, id) ? 1u : 0u);
        case GV_STRING:
            return cetta_term_key_bytes(tu_string_cstr(universe, id),
                                        tu_string_len(universe, id));
        case GV_INTERNAL_TAG:
            return CETTA_TERM_KEY_TAG ^
                   ((uint64_t)tu_internal_tag(universe, id) * UINT64_C(0x9e3779b97f4a7c15));
        default: {
            /* A bigint or a rational, valued as its atom is. */
            const Atom *atom = term_universe_peek_atom(universe, id);
            return atom ? cetta_term_key_grounded(atom) : CETTA_TERM_KEY_DEEP;
        }
        }
    case ATOM_EXPR: {
        CettaExprLen len = tu_arity(universe, id);
        uint64_t h = cetta_term_key_expression(len);
        for (CettaExprIndex i = 0u; i < len; i++)
            h = cetta_term_key_step(h, eq_key_id_at(universe, tu_child(universe, id, i),
                                                    depth + 1u));
        return h;
    }
    }
    return CETTA_TERM_KEY_DEEP;
}

static bool eq_key_id(const TermUniverse *universe, AtomId term, uint64_t *key) {
    if (!universe || term == CETTA_ATOM_ID_NONE || !key)
        return false;
    *key = eq_key_id_at(universe, term, 0u);
    return true;
}

/* ── Leaves ────────────────────────────────────────────────────────────── */

/* The profile the HE equality reads, where an evaluator links one. */
bool eval_current_uses_rust_he_compat_semantics(void) __attribute__((weak));

static bool eq_he_exact(void) {
    return !(eval_current_uses_rust_he_compat_semantics &&
             eval_current_uses_rust_he_compat_semantics());
}

static bool eq_same_bits(double x, double y) {
    return memcmp(&x, &y, sizeof(x)) == 0;
}

/* Two grounded atoms under DIALECT. */
static bool eq_grounded_atoms(EqDialect dialect, const Atom *a, const Atom *b) {
    if (dialect == EQ_HE && atom_is_number(a) && atom_is_number(b))
        return cetta_he_numbers_equal(a, b, eq_he_exact());
    if (a->ground.gkind != b->ground.gkind)
        return false;
    switch (a->ground.gkind) {
    case GV_INT:
        return a->ground.ival == b->ground.ival;
    case GV_FLOAT:
        /* PeTTa compares a float's bits, so a NaN is itself, and so does
         * tcalc's identity: interning compares floats by their bits, so a
         * NaN interned twice is one id, equal to itself, and 0.0 and -0.0
         * are two.  (HE's numbers are decided above.) */
        return eq_same_bits(a->ground.fval, b->ground.fval);
    case GV_BOOL:
        return a->ground.bval == b->ground.bval;
    case GV_STRING:
        return atom_string_len(a) == atom_string_len(b) &&
               memcmp(a->ground.sval, b->ground.sval, atom_string_len(a)) == 0;
    case GV_BIGINT:
        return atom_bigint_equal(a, b);
    case GV_RATIONAL:
        return cetta_rational_compare_cstr(atom_rational_cstr(a),
                                           atom_rational_cstr(b)) == 0;
    case GV_INTERNAL_TAG:
        return a->ground.ival == b->ground.ival;
    default:
        /* An opaque value: PeTTa's atom_eq decides it; HE never identifies
         * one, and tcalc's identity never merges one. */
        return dialect == EQ_PETTA && atom_eq((Atom *)a, (Atom *)b);
    }
}

/* ── Walks ─────────────────────────────────────────────────────────────────
 * Both walks keep their pairs on a stack of their own, so a deep term costs
 * memory, not C stack. */

typedef struct {
    const void *left, *right;
} EqPair;

typedef struct {
    EqPair inline_pairs[32];
    EqPair *pairs;
    size_t len, cap;
} EqStack;

static void eq_stack_init(EqStack *stack) {
    stack->pairs = stack->inline_pairs;
    stack->len = 0u;
    stack->cap = sizeof(stack->inline_pairs) / sizeof(stack->inline_pairs[0]);
}

static bool eq_stack_push(EqStack *stack, const void *left, const void *right) {
    if (stack->len == stack->cap) {
        size_t cap = stack->cap * 2u;
        EqPair *pairs = stack->pairs == stack->inline_pairs
            ? malloc(cap * sizeof(*pairs))
            : realloc(stack->pairs, cap * sizeof(*pairs));
        if (!pairs)
            return false;
        if (stack->pairs == stack->inline_pairs)
            memcpy(pairs, stack->inline_pairs, stack->len * sizeof(*pairs));
        stack->pairs = pairs;
        stack->cap = cap;
    }
    stack->pairs[stack->len++] = (EqPair){left, right};
    return true;
}

static void eq_stack_free(EqStack *stack) {
    if (stack->pairs != stack->inline_pairs)
        free(stack->pairs);
}

static bool eq_atoms(EqDialect dialect, const Atom *left, const Atom *right) {
    if (!left || !right)
        return false;
    EqStack stack;
    eq_stack_init(&stack);
    bool equal = eq_stack_push(&stack, left, right);
    while (equal && stack.len) {
        EqPair pair = stack.pairs[--stack.len];
        const Atom *a = pair.left, *b = pair.right;
        if (a->kind != b->kind) {
            equal = false;
            break;
        }
        switch (a->kind) {
        case ATOM_SYMBOL:
            equal = atom_symbol_current_id(a) == atom_symbol_current_id(b);
            break;
        case ATOM_VAR:
            equal = var_id_eq(a->var_id, b->var_id);
            break;
        case ATOM_GROUNDED:
            equal = eq_grounded_atoms(dialect, a, b);
            break;
        case ATOM_EXPR:
            if (a->expr.len != b->expr.len) {
                equal = false;
                break;
            }
            for (CettaExprLen i = a->expr.len; equal && i > 0u; i--)
                equal = eq_stack_push(&stack, a->expr.elems[i - 1u],
                                      b->expr.elems[i - 1u]);
            break;
        }
    }
    eq_stack_free(&stack);
    return equal;
}

/* Two recorded grounded leaves under DIALECT: integers and floats read in
 * place, every other pair as the atoms it is. */
static bool eq_grounded_ids(EqDialect dialect, const TermUniverse *universe,
                            AtomId a, const CettaTermHdr *ha,
                            AtomId b, const CettaTermHdr *hb) {
    GroundedKind ka = (GroundedKind)ha->subtag, kb = (GroundedKind)hb->subtag;
    if (ka == kb && ka == GV_INT)
        return tu_int(universe, a) == tu_int(universe, b);
    if (ka == kb && ka == GV_FLOAT) {
        double x = tu_float(universe, a), y = tu_float(universe, b);
        return dialect == EQ_HE ? x == y : eq_same_bits(x, y);
    }
    const Atom *left = term_universe_peek_atom(universe, a);
    const Atom *right = term_universe_peek_atom(universe, b);
    return left && right && left->kind == ATOM_GROUNDED &&
           right->kind == ATOM_GROUNDED &&
           eq_grounded_atoms(dialect, left, right);
}

static bool eq_ids(EqDialect dialect, const TermUniverse *universe,
                   AtomId left, AtomId right) {
    if (!universe || left == CETTA_ATOM_ID_NONE || right == CETTA_ATOM_ID_NONE)
        return false;
    EqStack stack;
    eq_stack_init(&stack);
    bool equal = eq_stack_push(&stack, (const void *)(uintptr_t)left,
                               (const void *)(uintptr_t)right);
    while (equal && stack.len) {
        EqPair pair = stack.pairs[--stack.len];
        AtomId a = (AtomId)(uintptr_t)pair.left, b = (AtomId)(uintptr_t)pair.right;
        const CettaTermHdr *ha = tu_hdr(universe, a), *hb = tu_hdr(universe, b);
        if (!ha || !hb) {
            /* A term kept as its image: compared as the atoms they are. */
            equal = eq_atoms(dialect, term_universe_peek_atom(universe, a),
                             term_universe_peek_atom(universe, b));
            continue;
        }
        /* PeTTa's and tcalc's equality are reflexive; HE's is not (a NaN, an
         * opaque value), so HE compares a term even with itself. */
        if (a == b && dialect != EQ_HE)
            continue;
        if (ha->tag != hb->tag) {
            equal = false;
            break;
        }
        switch ((AtomKind)ha->tag) {
        case ATOM_SYMBOL:
        case ATOM_VAR:
            equal = a == b;
            break;
        case ATOM_GROUNDED:
            equal = eq_grounded_ids(dialect, universe, a, ha, b, hb);
            break;
        case ATOM_EXPR: {
            CettaExprLen len = tu_arity(universe, a);
            if (len != tu_arity(universe, b)) {
                equal = false;
                break;
            }
            for (CettaExprLen i = len; equal && i > 0u; i--)
                equal = eq_stack_push(
                    &stack, (const void *)(uintptr_t)tu_child(universe, a, i - 1u),
                    (const void *)(uintptr_t)tu_child(universe, b, i - 1u));
            break;
        }
        }
    }
    eq_stack_free(&stack);
    return equal;
}

/* ── Identity ──────────────────────────────────────────────────────────────
 * Identity decides equality with a term, in every dialect, when the term is
 * built from symbols, variables, booleans and strings alone: under HE's,
 * PeTTa's and tcalc's equality two such terms are equal exactly when they
 * are one interned term.  Not a number, which HE compares by value across
 * representations (1 equals 1.0, and a NaN nothing); not an opaque value (a
 * state, a space, ...), never recorded, so never merged; not a carrier (an
 * expression headed by an internal tag, whose logical shape is not its
 * encoding), whose tag is a grounded leaf.  Read from the term's headers when
 * asked; interning records nothing for it. */

static bool eq_leaf_identity(const CettaTermHdr *hdr) {
    switch ((AtomKind)hdr->tag) {
    case ATOM_SYMBOL:
    case ATOM_VAR:
        return true;
    case ATOM_GROUNDED:
        return hdr->subtag == GV_BOOL || hdr->subtag == GV_STRING;
    case ATOM_EXPR:
        return true;
    }
    return false;
}

static bool eq_identity(const TermUniverse *universe, AtomId term) {
    if (!universe || term == CETTA_ATOM_ID_NONE)
        return false;
    EqStack stack;
    eq_stack_init(&stack);
    bool identity = eq_stack_push(&stack, (const void *)(uintptr_t)term, NULL);
    while (identity && stack.len) {
        AtomId t = (AtomId)(uintptr_t)stack.pairs[--stack.len].left;
        const CettaTermHdr *hdr = tu_hdr(universe, t);
        identity = hdr && eq_leaf_identity(hdr);
        if (identity && hdr->tag == ATOM_EXPR) {
            CettaExprLen len = tu_arity(universe, t);
            for (CettaExprIndex i = 0u; identity && i < len; i++)
                identity = eq_stack_push(
                    &stack, (const void *)(uintptr_t)tu_child(universe, t, i), NULL);
        }
    }
    eq_stack_free(&stack);
    return identity;
}

/* ── The instances ─────────────────────────────────────────────────────── */

static bool he_equal(const TermUniverse *u, AtomId a, AtomId b) {
    return eq_ids(EQ_HE, u, a, b);
}
static bool petta_equal(const TermUniverse *u, AtomId a, AtomId b) {
    return eq_ids(EQ_PETTA, u, a, b);
}
static bool tcalc_equal(const TermUniverse *u, AtomId a, AtomId b) {
    (void)u;
    return a != CETTA_ATOM_ID_NONE && a == b;
}

static bool dialect_identity(const TermUniverse *u, AtomId t) {
    return eq_identity(u, t);
}
static bool tcalc_identity(const TermUniverse *u, AtomId t) {
    (void)u;
    return t != CETTA_ATOM_ID_NONE;
}

static bool he_equal_atoms(const Atom *a, const Atom *b) {
    return eq_atoms(EQ_HE, a, b);
}
static bool petta_equal_atoms(const Atom *a, const Atom *b) {
    return eq_atoms(EQ_PETTA, a, b);
}
static bool tcalc_equal_atoms(const Atom *a, const Atom *b) {
    return eq_atoms(EQ_TCALC, a, b);
}

const CettaTermEquality cetta_term_equality_he = {
    "he", true, he_equal, dialect_identity, eq_key_id, he_equal_atoms, eq_key_atom,
};
const CettaTermEquality cetta_term_equality_petta = {
    "petta", false, petta_equal, dialect_identity, eq_key_id, petta_equal_atoms, eq_key_atom,
};
const CettaTermEquality cetta_term_equality_tcalc = {
    "tcalc", false, tcalc_equal, tcalc_identity, eq_key_id, tcalc_equal_atoms, eq_key_atom,
};

const CettaTermEquality *cetta_term_equality_of(CettaLanguageId language) {
    switch (language) {
    case CETTA_LANGUAGE_HE:
        return &cetta_term_equality_he;
    case CETTA_LANGUAGE_PETTA:
        return &cetta_term_equality_petta;
    default:
        return &cetta_term_equality_tcalc;
    }
}

/* The slot stores an ordinal plus one, leaving zero for an empty slot.
 * The array of representatives stays in insertion order after a resize. */
static bool ordinal_key(const CettaAtomOrdinals *t, Atom *a, uint32_t *key) {
    if (!t->equality) {
        *key = atom_hash(a);
        return true;
    }
    uint64_t k;
    if (!t->equality->key_atom(a, &k))
        return false;
    /* A number's significant bits may all be in the upper half. */
    k ^= k >> 30;
    k *= UINT64_C(0xbf58476d1ce4e5b9);
    *key = (uint32_t)(k ^ (k >> 32));
    return true;
}

static bool ordinal_equal(const CettaAtomOrdinals *t, Atom *a, Atom *b) {
    return t->equality ? t->equality->equal_atoms(a, b) : atom_eq(a, b);
}

static int32_t ordinal_lookup(const CettaAtomOrdinals *t, Atom *a, uint32_t *slot) {
    uint32_t key;
    if (t->scan || !ordinal_key(t, a, &key)) {
        *slot = UINT32_MAX;
        for (uint32_t i = 0; i < t->len; i++)
            if (ordinal_equal(t, t->items[i], a))
                return (int32_t)i;
        return -1;
    }
    *slot = t->slot_cap ? key & (t->slot_cap - 1u) : 0u;
    if (!t->slot_cap)
        return -1;
    while (t->slots[*slot]) {
        uint32_t i = t->slots[*slot] - 1u;
        if (ordinal_equal(t, t->items[i], a))
            return (int32_t)i;
        *slot = (*slot + 1u) & (t->slot_cap - 1u);
    }
    return -1;
}

int32_t cetta_atom_find(const CettaAtomOrdinals *t, Atom *a) {
    uint32_t slot;
    return ordinal_lookup(t, a, &slot);
}

static bool ordinal_grow(CettaAtomOrdinals *t) {
    if (t->slot_cap > UINT32_MAX / 2u)
        return false;
    uint32_t cap = t->slot_cap ? 2u * t->slot_cap : 64u;
    uint32_t *slots = calloc(cap, sizeof(*slots));
    if (!slots)
        return false;
    for (uint32_t i = 0; i < t->len; ++i) {
        uint32_t j;
        if (!ordinal_key(t, t->items[i], &j)) {
            free(slots);
            t->scan = true;
            return true;
        }
        j &= cap - 1u;
        while (slots[j])
            j = (j + 1u) & (cap - 1u);
        slots[j] = i + 1u;
    }
    free(t->slots);
    t->slots = slots;
    t->slot_cap = cap;
    return true;
}

int32_t cetta_atom_intern(CettaAtomOrdinals *t, Atom *a) {
    uint32_t slot;
    int32_t found = ordinal_lookup(t, a, &slot);
    if (found >= 0)
        return found;
    if (t->len == t->cap) {
        if (t->cap > INT32_MAX / 2u)
            return -1;
        uint32_t cap = t->cap ? t->cap * 2u : 16u;
        size_t bytes;
        if (__builtin_mul_overflow(cap, sizeof(*t->items), &bytes))
            return -1;
        Atom **items = realloc(t->items, bytes);
        if (!items)
            return -1;
        t->items = items;
        t->cap = cap;
    }
    if (slot != UINT32_MAX && t->len >= t->slot_cap / 2u) {
        if (!ordinal_grow(t))
            return -1;
        ordinal_lookup(t, a, &slot);
    }
    if (slot == UINT32_MAX)
        t->scan = true;
    else
        t->slots[slot] = t->len + 1u;
    t->items[t->len] = a;
    return (int32_t)t->len++;
}

void cetta_atom_ordinals_free(CettaAtomOrdinals *t) {
    free(t->items);
    free(t->slots);
    *t = (CettaAtomOrdinals){0};
}
