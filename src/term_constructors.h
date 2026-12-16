#ifndef CETTA_TERM_CONSTRUCTORS_H
#define CETTA_TERM_CONSTRUCTORS_H

#include "term_graph.h"

/* In a constructor presentation, (f x y) denotes a binary node named f.
 * The two optional symbol ids identify the graph's nullary list value
 * and binary list cell. Zero leaves that constructor uninterpreted.
 * Names, arities and parameter identities remain observable. */
typedef struct {
    SymbolId nil, cell;
} CettaTermConstructors;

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

/* Rigid equality uses the same constructor presentation as matching.
 * In particular, a repeated pair of sealed nodes is a coinductive
 * hypothesis. Storage refusal cannot establish disequality. */
CettaTermMatchStatus term_graph_equal_compounds(
    Atom *left, Atom *right, CettaTermConstructors constructors,
    bool (*leaf_eq)(Atom *, Atom *));

/* Read one constructor of a sealed graph, keeping recursive children
 * as graph references. Ordinary atoms pass through unchanged. */
Atom *term_graph_open_compound(Arena *arena, Atom *value, CettaTermConstructors syntax);

#endif
