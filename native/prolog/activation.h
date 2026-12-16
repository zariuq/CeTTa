#ifndef CETTA_PROLOG_ACTIVATION_H
#define CETTA_PROLOG_ACTIVATION_H

#include "internal.h"
#include "term_constructors.h"
#include "term_unify.h"

typedef struct PlScan {
    Pred *pred;
    Arena terms;
    Atom *goal, *projection, *answer;
    Atom **inputs;
    SearchContext search;
    ChoicePoint base;
    CettaTermConstructors constructors;
    const uint32_t *positions;
    size_t index, count;
    Cursor cursor;
    PlFrame *frames;
    CettaFrameIdentity locals;
    CettaCycleEquation *equations;
    CettaTermGraphAssumptions numbers;
    bool positional, indexed;
    Op primitive;
} Scan;

static inline bool same_leaf(Atom *a, Atom *b) {
    if (a->kind != b->kind)
        return false;
    switch (a->kind) {
    case ATOM_SYMBOL: return a->sym_id == b->sym_id;
    case ATOM_VAR: return var_id_eq(a->var_id, b->var_id);
    case ATOM_GROUNDED:
        if (a->ground.gkind != b->ground.gkind)
            return false;
        if (a->ground.gkind == GV_INT)
            return a->ground.ival == b->ground.ival;
        return a->ground.gkind == GV_FLOAT && a->ground.fval == b->ground.fval;
    default: return false;
    }
}
static inline bool meet(Scan *s, Atom *left, Atom *right, CettaCyclePolicy cycles) {
    CettaUnifyPolicy policy = {s->constructors, cycles, same_leaf, &s->equations};
    CettaUnifyStatus status = cetta_unify_compounds(&s->search, left, right, &policy);
    if (status == CETTA_UNIFY_OK)
        return true;
    if (status == CETTA_UNIFY_MISMATCH)
        return false;
    pl_exhausted();
}
bool pl_atom_arithmetic(Pl *, Name, Atom *const *);
Name pl_symbol_spelling(Pl *, SymbolId);
void pl_fresh_slots(Scan *, PlFrame *, uint32_t);
bool pl_term_operation(Name, unsigned, Op);
bool pl_apply_term(Pl *, Name, unsigned, Op, Atom *const *);
Term *pl_observe_term(Pl *, Atom *, Atom *);

#endif
