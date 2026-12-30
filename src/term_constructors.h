#ifndef CETTA_TERM_CONSTRUCTORS_H
#define CETTA_TERM_CONSTRUCTORS_H

#include "term_graph.h"

/* In a constructor presentation, (f x y) denotes a binary node named f.
 * The two optional symbol ids identify the graph's nullary list value
 * and binary list cell. Zero leaves that constructor uninterpreted.
 * When nil_is_term is set the empty list is a nullary application.
 * Its head symbol can then also occur as an ordinary atomic value.
 * Names, arities and parameter identities remain observable. */
typedef struct {
    SymbolId nil, cell;
    bool nil_is_term;
} CettaTermConstructors;

static inline bool cetta_term_is_nil(const Atom *a, CettaTermConstructors syntax) {
    if (!syntax.nil)
        return false;
    if (syntax.nil_is_term) {
        if (a->kind != ATOM_EXPR || a->expr.len != 1 || !a->expr.elems[0])
            return false;
        a = a->expr.elems[0];
    }
    return a->kind == ATOM_SYMBOL && atom_symbol_current_id(a) == syntax.nil;
}

static inline Atom *cetta_term_nil(Arena *pool, CettaTermConstructors syntax) {
    if (!syntax.nil)
        return NULL;
    Atom *name = atom_symbol_id(pool, syntax.nil);
    return name && syntax.nil_is_term ? atom_expr(pool, &name, 1) : name;
}

/* Index by the unfolding up to a renaming. Use variant matching to
 * resolve collisions. leaf_hash must respect equality of nonvariables. */
uint32_t term_graph_variant_hash(Atom *atom, CettaTermConstructors syntax,
                                 uint32_t (*leaf_hash)(Atom *));

/* Decide a variant without exporting the renaming. The caller supplies
 * well-formed constructor terms and a reflexive equality on rigid leaves.
 * Closed shared subterms can be skipped. Shared open subterms still
 * constrain the same renaming as their siblings. */
CettaTermMatchStatus term_graph_variants(Atom *left, Atom *right,
    CettaTermConstructors constructors, bool (*leaf_eq)(Atom *, Atom *));

/* Same protected-subject and lifetime contract as term_graph_match_many.
 * The caller supplies well-formed symbol-headed compounds and chooses
 * leaf equality independently of constructor syntax and direction. */
CettaTermMatchStatus term_graph_match_compounds(
    Arena *arena, const CettaTermMatchPair *pairs, size_t count,
    CettaTermMatchMode mode, CettaTermConstructors constructors,
    bool (*leaf_eq)(Atom *, Atom *), CettaTermMatch *out);

/* Check all reachable constructors and scalar leaves, including a
 * sealed node's actual parameters. Variables must be ordinary syntax
 * or parameters, never rigid payloads hidden inside graph leaves. */
typedef bool (*CettaConstructorCheck)(SymbolId head, uint32_t arity, const Atom *leaf);
CettaTermMatchStatus term_graph_check_compounds(
    Atom *root, CettaTermConstructors constructors, CettaConstructorCheck accepts);

/* The first occurrence of each free variable, left to right in
 * constructor order. A subgraph can expose its parameters in a
 * different order from their allocation. On success the caller owns
 * the map and its entries borrow the original variables. */
struct CettaVarMap;
CettaTermMatchStatus term_graph_compound_variables(
    Atom *root, CettaTermConstructors constructors, struct CettaVarMap *variables);

/* Number of cells before nil or a variable. An improper or cyclic
 * spine is a mismatch. A cycle through an element is immaterial. */
CettaTermMatchStatus term_graph_compound_list(
    Atom *list, CettaTermConstructors constructors, size_t *length, bool *partial);

/* A prefix visiting every element, in order of first visit. On a
 * periodic spine it can include repeats and is not a cardinality.
 * Only consumers insensitive to later repetitions can use this bound. */
CettaTermMatchStatus term_graph_compound_list_cover(
    Atom *list, CettaTermConstructors constructors, size_t *length, bool *partial);

/* Rigid equality uses the same constructor presentation as matching.
 * In particular, a repeated pair of sealed nodes is a coinductive
 * hypothesis. Storage refusal cannot establish disequality. */
CettaTermMatchStatus term_graph_equal_compounds(
    Atom *left, Atom *right, CettaTermConstructors constructors,
    bool (*leaf_eq)(Atom *, Atom *));

/* A constructor has a name and arity. A leaf has only its atom.
 * The kind keeps the empty list distinct from an explicit nullary
 * constructor with the same spelling. Parameters have been resolved. */
typedef struct {
    SymbolId name;
    uint32_t arity;
    Atom *leaf;
    CettaTermGraphKind kind;
} CettaTermLabel;
typedef int (*CettaCompareLabels)(CettaTermLabel, CettaTermLabel, void *);
/* Resolve a variable to its representative or outer constructor under
 * one fixed substitution. The returned graph is borrowed for the read. */
typedef const Atom *(*CettaReadVariable)(void *context, const Atom *var);

/* First occurrences after following the bindings of a well-formed term.
 * The substitution stays fixed for the walk. The callback returns a free
 * representative or constructor, or NULL to interrupt the read. The map
 * borrows those representatives and is published only on success. */
CettaTermMatchStatus term_graph_variables_under(
    Atom *root, CettaTermConstructors constructors, CettaReadVariable read,
    void *context, struct CettaVarMap *variables);

/* Observe the first unequal label in left-to-right depth-first order.
 * After prefix compound visits, expand each pair of views once. The
 * caller chooses where to begin identifying repeated pairs because
 * it can affect which difference is observed on a cyclic path.
 * Equal labels must have the same arity. This is a traversal policy,
 * independent of the partial order used by term_graph_value_compare. */
CettaTermOrder term_graph_compare_compounds(
    Atom *left, Atom *right, CettaTermConstructors constructors,
    uint8_t prefix, CettaCompareLabels compare, void *context);
CettaTermOrder term_graph_compare_under(
    Atom *left, Atom *right, CettaTermConstructors constructors,
    uint8_t prefix, CettaCompareLabels compare, CettaReadVariable read, void *context);
CettaTermMatchStatus term_graph_equal_under(
    Atom *left, Atom *right, CettaTermConstructors constructors,
    bool (*leaf_eq)(Atom *, Atom *), CettaReadVariable read, void *context);
/* The order by the first unequal arguments, which two cyclic terms need not
 * have. The result is then INCOMPARABLE, and CYCLE holds the two subterms at
 * which the comparison meets itself. */
CettaTermOrder term_graph_order_under(
    Atom *left, Atom *right, CettaTermConstructors constructors, CettaCompareLabels compare,
    CettaReadVariable read, void *context, Arena *arena, Atom *cycle[2]);

/* Read one constructor of a sealed graph, keeping recursive children
 * as graph references. Ordinary atoms pass through unchanged. */
Atom *term_graph_open_compound(Arena *arena, Atom *value, CettaTermConstructors syntax);
/* An ordinary spelling can be reserved by the list presentation.
 * When rebuilding or comparing constructors, keep the resolved kind
 * alongside that spelling so an explicit constructor round-trips. */
Atom *term_graph_open_labelled(Arena *arena, Atom *value, CettaTermConstructors syntax,
                               CettaTermGraphKind *kind);

#endif
