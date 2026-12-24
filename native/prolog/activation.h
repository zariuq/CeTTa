#ifndef CETTA_PROLOG_ACTIVATION_H
#define CETTA_PROLOG_ACTIVATION_H

#include "internal.h"
#include "term_constructors.h"
#include "term_unify.h"
#include "answer_storage.h"

/* A state of the store that the query can return to. */
typedef struct {
    ChoicePoint point;
    BindingsBuilderWriteMark writes;
    PlFrame *frames;
    uint32_t placed, replaced;
    size_t linked; /* so many terms had been linked */
    bool seen;     /* SEEN has it */
    bool again;    /* the last of LINKED was noted when the query returned here */
} PlState;
/* From the position WRITES in the store's log on, a retry gives the variables
 * up to NUMBER back what they held. */
typedef struct {
    uint32_t writes, number;
} PlKnown;
/* A term that was stored for good as it is: not a copy, but the term of the
 * branch that built it. OF is the global variable that has it. Without OF the
 * argument whose number is PLACE does. */
typedef struct {
    struct PlGlobal *of;
    Atom *term;
    uint32_t place, placed;
    BindingsBuilderWriteMark writes;
    uint64_t epoch;
    ArenaMark top;
} PlLinked;
typedef struct PlScan {
    Pred *pred;
    Arena terms;
    Atom *goal, *projection, *answer;
    Atom **inputs;
    SearchContext search;
    /* The store as it was before anything of this query was built. If it was
     * GIVEN by the query before, it has the terms of global variables, and
     * nothing in it can be undone. TOUCHED: one of the variables with a number
     * that it had then got another content for good. */
    struct {
        PlState state;
        WakeMark wake;
        ArenaMark kept;
        bool given, touched;
    } start;
    PlState base;
    CettaTermConstructors constructors;
    bool (*equal)(Atom *, Atom *);
    const uint32_t *positions;
    size_t index, count;
    Cursor cursor;
    PlFrame *frames;
    /* ORDERED: something asked for the ages of variables since the latest
     * collection. */
    bool printed, ordered;
    /* The frame of new slots. The store opens it below the first mark that
     * can see it, so that a retry leaves it open. */
    CettaFrameIdentity locals;
    /* In a program that assigns arguments, an argument that can be assigned
     * is a variable, its place, and every other variable gets its number at
     * its first use. PLACED is the last number given out, in the order of
     * creation: of two free variables the younger refers to the older.
     * A retry takes numbers back, but not those up to HELD, which a value
     * stored for good can mention. Such values lie in KEPT. No number above
     * STORED has a content that was stored for good. */
    CettaFrameIdentity fields;
    uint32_t placed, held, stored;
    size_t assigned;   /* so many constructors had places when this query began */
    uint32_t replaced; /* so many contents would come back in place of others */
    Arena *kept;
    /* A linked term keeps what its variables held when it was stored. A
     * retry takes back only the change of a variable that an alternative
     * knew which was still open at the next store for good, or that was
     * there at a store for good before the change. */
    struct {
        PlKnown *items;
        size_t count, room;
    } seen;
    struct {
        PlLinked *items;
        size_t count, room;
    } linked;
    bool due; /* the program asked for a collection */
    bool open_position; /* the last arg/3 had none */
    bool own_places;    /* some frame has PL_OWN_PLACE */
    bool opened;
    CettaAnswerStorageAccount *answers;
    /* What waited for the variables bound before this has been woken. */
    BindingsBuilderWriteMark woken;
    size_t retained;
    /* When the next collection was due before answers of findall/3 put it
     * off, or 0. */
    size_t budget;
    /* What a collection saves besides storage of its own: what the index
     * of ages reads again, and rebuilt clause stores kept for this search. */
    size_t charge;
    uint64_t issued;
    CettaTermGraphAssumptions keys; /* for one walk through closed graphs */
    /* ONLY_FACTS: the query is one call of a predicate that has no rules. */
    bool only_facts, positional, indexed;
    bool marked; /* the store has, or had, a mark on a cycle */
    Op primitive;
    struct PlVariableOrder *order;
    Arena *survivor;
    size_t last_full;
} Scan;

static inline uint64_t pl_slot_label(const PlFrame *f, uint32_t i) {
    return f->label_base == PL_OWN_LABELS ? f->labels[i] : f->label_base ? f->label_base + i : 0;
}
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
        if (a->ground.gkind == GV_BIGINT || a->ground.gkind == GV_RATIONAL)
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
    CettaUnifyPolicy policy = {s->constructors, cycles, s->equal, &s->marked, PL_ORDER_PREFIX,
                               s->fields};
    CettaUnifyStatus status = cetta_unify_compounds(&s->search, left, right, &policy);
    if (status == CETTA_UNIFY_OK)
        return true;
    if (status == CETTA_UNIFY_MISMATCH)
        return false;
    pl_exhausted();
}

/* Whether A is a numbered variable: a place, or one that has been used. */
static inline bool pl_is_field(const Scan *s, const Atom *a) {
    return a->kind == ATOM_VAR && !cetta_frame_identity_is_none(s->fields) &&
           cetta_frame_identity_eq(a->var_id.epoch, s->fields);
}
/* No retry reaches the storage of A. A closed term there never changes. */
static inline bool pl_lasts(const Scan *s, const Atom *a) {
    return (s->kept && a->arena_id == s->kept->identity) ||
           (s->survivor && a->arena_id == s->survivor->identity);
}
uint32_t pl_new_fields(Scan *, uint32_t);
Arena *pl_kept(Scan *);
Atom *pl_field(Scan *, Arena *, uint32_t);
void pl_into_place(Pl *, Atom *place, Atom *value);
/* What a call built only to look at it. */
typedef struct {
    ArenaMark terms;
    BindingsBuilderWriteMark writes;
    const void *joined; /* the last edit of the variable order */
} PlTemporary;
PlTemporary pl_temporary(Scan *);
void pl_release_temporary(Scan *, PlTemporary);
void pl_refer(Pl *, Atom *place, Atom *v, bool lasting);
void pl_hold(Pl *, Atom *place, Atom *value);
void pl_link(Pl *, Atom *place, Atom *value);
void pl_note_stored(Pl *);
/* A linked term is noted after the write for good that links it. The room for
 * the note is made before that write, so that nothing can come between them. */
void pl_ready_to_link(Pl *);
void pl_note_linked(Pl *, struct PlGlobal *of, const Atom *place, Atom *term);
bool pl_is_new(Pl *, const Atom *);
Atom *pl_first_use(Pl *, Atom *);
/* The arguments of a compound come into being together, when it is opened. One
 * that stands after a part that is still to be built only reserves its number,
 * because its variable can occur in that part first. The lowest bit of its
 * address is set till then, as that of a copy that is not finished. */
static inline bool pl_pending(const Atom *a) {
    return (uintptr_t)a & 1;
}
static inline Atom *pl_pend(const Atom *a) {
    return (Atom *)((uintptr_t)a ^ 1);
}
Atom *pl_claim(Pl *, Atom *own, Atom *value);
/* The value that a new reference to A has. It keeps that value when A is a
 * place that is assigned later, and follows A while A is free. */
static inline Atom *pl_settle(Pl *p, Atom *a) {
    return a && a->kind == ATOM_VAR && pl_assigns(p) ? pl_first_use(p, a) : a;
}
PlValueUse pl_assign(Pl *, Name, Atom *const *);

/* A nested call returns to the private slot in its continuation.
 * A tail call has already inherited the same return address. */
static inline Atom **pl_result_slot(PlFrame *f, Goal *rest) {
    return &rest->compiled.frame->slots[f->delivery - 2];
}

static inline bool pl_match_column(Pl *p, Goal *g, unsigned i, Term *value) {
    return pl_match_terms(p, &g->row_inputs[i], &value, 1, NULL);
}
/* The first protected operation can supply a ground result directly.
 * A throw restores the original variable before matching the catcher. */
static inline bool supply(Pl *p, Atom *dest, Atom *value, CettaCyclePolicy cycles) {
    Handler *h = p->run.step_handler;
    if (h && h->checkpoint && dest && h->original == dest && !pl_assigns(p)) {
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
bool pl_try_catcher(Pl *, const Goal *, Atom *);
bool pl_atom_arithmetic(Pl *, Name, Atom *const *);
Name pl_symbol_spelling(Pl *, SymbolId);
Atom *pl_ordered_image(Pl *, Atom *);
Atom *pl_fresh_image(Pl *, Atom *);
Atom *pl_fresh_pair(Pl *, Atom *);
Atom *pl_copied_term(Pl *, Atom *, bool duplicate, bool waits);
void pl_build_images(Pl *, Atom **, size_t, size_t listed);
bool pl_has_places(Pl *, const Atom *);
Atom *pl_lasting_copy(Pl *, Atom *value, Atom **old, bool image, bool waits);
Atom *pl_mark(Pl *, Arena *, Atom *);
Atom *pl_lasting_term(Pl *, Atom *);
bool pl_list_output(Pl *, Atom *);
PlFrame *pl_variable_frame(Scan *, Atom *);
struct PlVariableOrder *pl_variable_order(Pl *);
uint32_t pl_variable_age(struct PlVariableOrder *, VarId);
uint64_t pl_variable_label(Pl *, struct PlVariableOrder *, VarId, uint32_t *);
int pl_compare_active(Pl *, Atom *, Atom *);
static inline Atom *pl_input(Pl *p, const Code *code, PlFrame *f, unsigned i) {
    if (i < 2 && !pl_names_procedure(code) && code->literal[i] &&
        !(code->literal[i]->kind == ATOM_EXPR && pl_assigns(p)))
        return code->literal[i];
    Term *t = raw_arg(code->term, i);
    return pl_tag(t) == VARIABLE ? pl_settle(p, f->slots[pl_variable_id(t)])
                                : pl_frame_atom(p, &p->run.scan->terms, t, f);
}
bool pl_run_primitive(Pl *, const Code *, PlFrame *);
size_t pl_sort_active(Pl *, Atom **, size_t, size_t width, bool, bool);
Goal *pl_invoke_clauses(Pl *, Pred *, Atom *, Goal *);
bool pl_project_fact(Pl *, Goal *, Atom *const *, Clause *, bool);
Goal *pl_collect_shared(Pl *, Goal *, Name, unsigned arity, Atom *const *args, Atom *generator,
                        Atom *hidden);
/* The DELIVERY of a frame that holds one variable with an attribute. That
 * variable has a place of its own in standard order. */
enum { PL_OWN_PLACE = UINT32_MAX };
/* The variable OWN, in a frame after PARENT, has a place of its own. */
PlFrame *pl_own_place(Scan *, PlFrame *parent, Atom *own);
/* A variable that a unification binds, and what to. If that is an open
 * variable, END is the last one of the references. */
typedef struct {
    VarId var, end;
    Atom *value;
    bool open;
} PlEquation;
/* The bindings that make two terms equal, the latest first; FALSE when none
 * do. The caller drops them. A cyclic term's VALUE does not outlive the call. */
bool pl_unifier(Pl *, Atom *, Atom *, PlEquation **, size_t *);
/* The items in front of REST, or of the empty list. */
Atom *pl_atom_list(Pl *, Atom *const *, size_t, Atom *rest);
bool pl_variable_precedes(Pl *, VarId, VarId);
Atom *pl_waiting_for(Pl *, Atom *);
void pl_wait_again(Pl *, Atom *, bool lasts);
Goal *pl_equation(Pl *, Atom *, Atom *, Goal *next);
Goal *pl_wait_in_group(Pl *, Atom *key, Atom *const *lists, size_t, Goal *next);
void pl_keep_waiting(Pl *, Atom *);
void pl_waited_variables(Pl *, Atom *list, bool live, CettaVarMap *);
/* For a collection: VALUE waited for VARS from the state FIRST to the state
 * LAST, in SLOT, or if it LASTS, will do so when the query returns to one of
 * them. It was suspended in the state SINCE. Versions of one GOAL can have
 * other values or fewer variables. If it STAYS, the last reader that sees it
 * has this LEVEL. NEXT is another version with the same one. */
typedef struct {
    Atom *value, **vars;
    uint32_t count, goal, first, last, since, level, next;
    size_t slot;
    bool lasts, stays;
} PlWaited;
size_t pl_waited(Pl *, const uint32_t *marks, uint32_t states, PlWaited **);
const uint32_t *pl_move_waits(Pl *, Delays *to, const uint32_t *marks, uint32_t states,
                              const PlWaited *, size_t, Arena *lasting);
bool pl_marks_residue(const PlWaited *);
size_t pl_delay_bytes(const Delays *);
bool pl_copy_waiting(Pl *, Atom *, Atom *, bool duplicate);
Atom *pl_with_waiting(Pl *, Atom *term, Atom *known);

Atom *pl_without_waiting(Pl *, Atom *pair, Atom **list);
Atom *pl_residual_goals(Pl *, Atom *);
/* Its answer can depend on the hooks that a unification calls. */
bool pl_tries_unification(Name, unsigned);
Goal *pl_each_argument(Pl *, Goal *, const Code *, Goal *rest);
bool pl_waits_for(Pl *, const Atom *);
Goal *pl_suspension_goal(Pl *, Goal *, Atom *);
void pl_fresh_slots(Scan *, PlFrame *, uint32_t);
/* The two parts of an interned atom, each split by one more retry. */
typedef struct {
    Atom *left, *right;
    SymbolSpelling text;
    bool string;
} PlSplit;
/* Variables that an operation makes one at a time. It can make a few, or
 * thousands. */
typedef struct {
    PlFrame *frame;
    uint32_t room;
} PlMade;
Atom *pl_new_variable(Pl *, Arena *, PlMade *);
Goal *pl_concat_goal(Pl *, Goal *, Atom *const *, bool string);
bool pl_run_command(Pl *, Atom *call);
bool pl_next_answer(Pl *, Goal *);
bool pl_next_split(Pl *, Goal *);
Atom *pl_open_term(Scan *, Atom *);
bool pl_apply_term(Pl *, Name, unsigned, Op, Atom *const *);
Tag pl_constructor_category(Scan *, const Atom *);
/* A collection takes along what a cursor, an open collection, a table or
 * its producer keeps outside the goals. */
struct PlSlice *pl_move_slice(Arena *, const struct PlSlice *);
Atom **pl_collected_roots(Collector *);
void pl_retain_table(struct PlTable *, Arena *);
struct PlProducer *pl_move_producers(Pl *, Arena *);
Term *pl_observe_term(Pl *, Atom *, Atom *);
Term *pl_observe_tuple(Pl *, Term *, PlFrame *);
Term *pl_output_term(Pl *, Atom *, Atom *, bool);

#endif
