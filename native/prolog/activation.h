#ifndef CETTA_PROLOG_ACTIVATION_H
#define CETTA_PROLOG_ACTIVATION_H

#include "internal.h"
#include "term_constructors.h"
#include "term_unify.h"
#include "answer_storage.h"

typedef struct PlScan {
    Pred *pred;
    Arena terms;
    Atom *goal, *projection, *answer;
    Atom **inputs;
    SearchContext search;
    ChoicePoint base;
    CettaTermConstructors constructors;
    bool (*equal)(Atom *, Atom *);
    const uint32_t *positions;
    size_t index, count;
    Cursor cursor;
    PlFrame *frames, *roots;
    bool crossed, printed;
    /* A paused binding trail can still read borrowed clause constants
     * while its continuation is operating on a different heap. */
    uint64_t paused_epoch;
    uint64_t *root_labels;
    CettaFrameIdentity locals;
    CettaAnswerStorageAccount *answers;
    size_t retained;
    uint64_t issued;
    CettaCycleEquation *equations;
    CettaTermGraphAssumptions numbers;
    bool positional, indexed;
    Op primitive;
#ifdef CETTA_PROLOG_OBSERVE
    Pl *owner;
#endif
    struct PlVariableOrder *order;
    Arena *survivor;
    size_t last_full;
} Scan;

/* The compacted root packs survivors of distinct activations, whose
 * original visible names need no longer form one consecutive range. */
static inline uint64_t pl_slot_label(Scan *s, PlFrame *f, uint32_t i) {
    if (f == s->roots && s->root_labels && s->root_labels[i])
        return s->root_labels[i];
    return f->label_base ? f->label_base + i : 0;
}
static inline bool same_leaf(Atom *a, Atom *b) {
    if (a->kind != b->kind)
        return false;
    switch (a->kind) {
    case ATOM_SYMBOL: return atom_symbol_current_id(a) == atom_symbol_current_id(b);
    case ATOM_VAR: return var_id_eq(a->var_id, b->var_id);
    case ATOM_GROUNDED:
        if (a->ground.gkind != b->ground.gkind)
            return false;
        if (a->ground.gkind == GV_INT)
            return a->ground.ival == b->ground.ival;
        if (a->ground.gkind == GV_BIGINT)
            return atom_eq(a, b);
        if (a->ground.gkind == GV_FOREIGN)
            return a->ground.ptr == b->ground.ptr;
        if (a->ground.gkind == GV_STRUCTURAL)
            return atom_structural_equal(a, b);
        if (a->ground.gkind == GV_STRING)
            return atom_string_equal(a, b);
        return a->ground.gkind == GV_FLOAT && a->ground.fval == b->ground.fval;
    default: return false;
    }
}
static inline bool exact_leaf(Atom *a, Atom *b) {
    if (a->kind == ATOM_GROUNDED && a->ground.gkind == GV_FLOAT)
        return b->kind == ATOM_GROUNDED && b->ground.gkind == GV_FLOAT &&
               !memcmp(&a->ground.fval, &b->ground.fval, sizeof(double));
    return same_leaf(a, b);
}
static inline bool meet(Scan *s, Atom *left, Atom *right, CettaCyclePolicy cycles) {
    PL_OBSERVE(s->owner, PL_SEEN_SHARED_UNIFY);
    CettaUnifyPolicy policy = {s->constructors, cycles, s->equal, &s->equations, PL_ORDER_PREFIX};
    CettaUnifyStatus status = cetta_unify_compounds(&s->search, left, right, &policy);
    if (status == CETTA_UNIFY_OK)
        return true;
    if (status == CETTA_UNIFY_MISMATCH)
        return false;
    pl_exhausted();
}

/* A nested call returns to the private slot in its continuation.
 * A tail call has already inherited the same return address. */
static inline Atom **pl_result_slot(PlFrame *f, Goal *rest) {
    return &rest->compiled.frame->slots[f->delivery - 2];
}

/* A closed result needs no variable map. Match every supplied column
 * in the caller's environment so repeated outputs impose equality. */
static inline bool pl_match_closed(Pl *p, Atom *dest, Term *term) {
    Scan *s = p->run.scan;
    Atom *value = pl_capture_term(p, term, &s->terms);
    if (!value || atom_has_vars(value))
        pl_exhausted();
    return meet(s, dest, value, CETTA_CYCLE_CLOSE);
}
static inline bool pl_match_column(Pl *p, Goal *g, unsigned i, Term *value) {
    return g->term ? unify(p, raw_arg(deref(g->term), i), value)
                   : pl_match_closed(p, g->row_inputs[i], value);
}
/* The first protected operation can supply a ground result directly.
 * A throw restores the original variable before matching the catcher. */
static inline bool supply(Pl *p, Atom *dest, Atom *value, CettaCyclePolicy cycles) {
    Handler *h = p->run.step_handler;
    if (h && h->checkpoint && dest && h->original == dest) {
        Goal *scope = h->scope;
        Atom **slot = &scope->compiled.frame->slots[scope->compiled.code->output - 1];
        if (*slot == dest) {
            if (!atom_has_vars(value)) {
                *slot = value;
                return true;
            }
            /* Even an apparent no-op may expose the variable to a
             * later alias. Only the first assignment has this right. */
            h->original = NULL;
        }
    }
    return meet(p->run.scan, dest, value, cycles);
}
bool pl_match_catcher(Pl *, Goal *, Atom *);
bool pl_atom_arithmetic(Pl *, Name, Atom *const *);
Name pl_symbol_spelling(Pl *, SymbolId);
Atom *pl_ordered_image(Pl *, Atom *);
Atom *pl_fresh_image(Scan *, Atom *);
bool pl_list_output(Pl *, Atom *);
PlFrame *pl_variable_frame(Scan *, Atom *);
struct PlVariableOrder *pl_variable_order(Pl *);
uint32_t pl_variable_age(struct PlVariableOrder *, VarId);
int pl_compare_active(Pl *, Atom *, Atom *);
static inline Atom *pl_input(Pl *p, const Code *code, PlFrame *f, unsigned i) {
    if (i < 2 && code->supply.kind != PL_SUPPLY_PROCEDURE && code->literal[i])
        return code->literal[i];
    Term *t = raw_arg(code->term, i);
    return pl_tag(t) == VARIABLE ? f->slots[pl_variable_id(t)]
                                : pl_frame_atom(p, &p->run.scan->terms, t, f);
}
bool pl_run_primitive(Pl *, const Code *, PlFrame *);
size_t pl_sort_active(Pl *, Atom **, size_t, bool, bool);
Goal *pl_invoke_clauses(Pl *, Pred *, Atom *, Goal *);
bool pl_project_fact(Pl *, Goal *, Atom *const *, Clause *, bool);
Goal *pl_collect_shared(Pl *, Goal *, Name, Atom *, Atom *, Atom *, Atom *);
void pl_fresh_slots(Scan *, PlFrame *, uint32_t);
Goal *pl_concat_goal(Pl *, Goal *, Atom *const *);
bool pl_next_split(Pl *, Goal *);
bool pl_apply_term(Pl *, Name, unsigned, Op, Atom *const *);
Tag pl_constructor_category(Scan *, const Atom *);
Term *pl_observe_term(Pl *, Atom *, Atom *);
Term *pl_observe_tuple(Pl *, Term *, PlFrame *);
Term *pl_output_term(Pl *, Atom *, Atom *, PlFrame *);

#endif
