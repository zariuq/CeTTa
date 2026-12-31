#ifndef CETTA_PROLOG_ACTIVATION_H
#define CETTA_PROLOG_ACTIVATION_H

#include <stdatomic.h>
#include "host_services.h"
#include "internal.h"
#include "term_constructors.h"
#include "term_unify.h"
/* A term and its reachable attributes, captured together and reopened
 * with fresh variables for each observation. */
typedef struct {
    Atom *term;
    bool waits;
} PlStoredTerm;
PlStoredTerm pl_store_term(Pl *, Arena *, Atom *);
Atom *pl_restore_term(Pl *, const PlStoredTerm *);

/* An independent lifetime for a freshenable message. */
typedef struct {
    CettaAnswerStorage *storage;
    PlStoredTerm value;
} PlMessage;
PlMessage pl_message(Pl *, Atom *);
void pl_release_message(PlMessage *);
typedef struct PlPosted {
    struct PlPosted *next;
    PlMessage message;
    bool interruptible, masked;
} PlPosted;
void pl_drop_posted(Pl *, PlSignalQueue *);
bool pl_pending_post(const Pl *);
Goal *pl_deliver_post(Pl *, Goal *);

/* Registration captures the goal independently of the reversible store.
 * The top of this arena is the newest action not yet dispatched. Marks
 * retain the prefix that the restored branch still owns. */
typedef struct PlUndo {
    struct PlUndo *previous;
    ArenaMark before;
    Atom *goal;
    bool waits;
} PlUndo;
typedef struct PlUndoLog {
    Arena store;
    PlUndo *top;
} PlUndoLog;

typedef struct PlCondition {
    struct PlSupportNode *node;
    Atom *instance;
    union {
        Atom *moved;
        size_t start; /* a nested conjunction when node is NULL */
    };
    bool negative;
} PlCondition;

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
    /* A client can ask for all restrictions of the proof even if
     * the projection does not reach the variables they watch. */
    bool observe_residue;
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
    /* A moving collection separates the continuation from its value
     * graph. Count the continuation and the scalar cells first copied
     * for its slots as local storage, wherever the arenas put them. */
    size_t continuation_bytes, slot_bytes;
    /* Threshold before the first list delivery since collection, or 0. */
    size_t budget;
    /* What a collection saves besides storage of its own: what the index
     * of ages reads again, and rebuilt clause stores kept for this search. */
    size_t charge;
    uint64_t issued;
    CettaTermGraphAssumptions keys; /* for one walk through closed graphs, see pl_new_walk */
    /* ONLY_FACTS: the query is one call of a predicate that has no rules. */
    bool only_facts, positional, indexed;
    bool marked; /* the store has, or had, a mark on a cycle */
    Op primitive;
    struct PlVariableOrder *order;
    Arena *survivor;
    size_t last_full;
} Scan;
/* A walk remembers the parts of closed graphs that it met by their addresses.
 * They say nothing to the next one, which can find other terms there. */
static inline void pl_new_walk(Scan *s) {
    if (s->keys.carrier_cap)
        term_graph_assumptions_free(&s->keys);
}

/* Observing an activation names its existing range of variables. A
 * nullary activation also needs a distinct name if it is inspected. */
static inline uint64_t pl_frame_base(Pl *p, PlFrame *f) {
    if (!f->label_base) {
        f->label_base = p->serial + 1;
        p->serial += f->count ? f->count : 1;
    }
    return f->label_base;
}
static inline uint64_t pl_slot_label(const PlFrame *f, uint32_t i) {
    return f->label_base == PL_OWN_LABELS ? f->labels[i] : f->label_base ? f->label_base + i : 0;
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
/* LOCATIONS is the frame of the variables that others refer to. */
static inline CettaUnifyPolicy pl_unification(Scan *s, CettaCyclePolicy cycles,
                                              CettaFrameIdentity locations) {
    return (CettaUnifyPolicy){.constructors = s->constructors, .cycles = cycles,
                              .leaf_equal = s->equal, .marked = &s->marked,
                              .prefix = PL_ORDER_PREFIX, .locations = locations};
}
bool pl_not_unified(Pl *, Atom *left, Atom *right, CettaUnifyStatus);
static inline bool pl_meet(Pl *p, Atom *left, Atom *right, CettaCyclePolicy cycles) {
    Scan *s = p->run.scan;
    CettaUnifyPolicy policy = pl_unification(s, cycles, s->fields);
    CettaUnifyStatus status = cetta_unify_compounds(&s->search, left, right, &policy);
    return status == CETTA_UNIFY_OK ||
           (status != CETTA_UNIFY_MISMATCH && pl_not_unified(p, left, right, status));
}
/* Unify as the flag occurs_check has it. This can raise an error. */
static inline bool meet(Pl *p, Atom *left, Atom *right) {
    return pl_meet(p, left, right, p->cycles);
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
    return pl_meet(p, dest, value, cycles);
}
bool pl_match_catcher(Pl *, Goal *, Atom *);
bool pl_try_catcher(Pl *, const Goal *, Atom *, Atom **condition);
bool pl_atom_arithmetic(Pl *, Name, Atom *const *);
Name pl_symbol_spelling(Pl *, SymbolId);
Atom *pl_ordered_image(Pl *, Atom *);
Atom *pl_fresh_image(Pl *, Atom *);
Atom *pl_read_image(Pl *, Atom *, const CettaAnswerStorage *);
Atom *pl_table_instance(Pl *, Atom *call, Atom *answer);
Atom *pl_fresh_pair(Pl *, Atom *);
Atom *pl_copied_term(Pl *, Atom *, bool duplicate, bool waits);
void pl_build_images(Pl *, Atom **, size_t, size_t listed);
bool pl_has_places(Pl *, const Atom *);
Atom *pl_lasting_copy(Pl *, Atom *value, Atom **old, bool image, bool waits);
Atom *pl_mark(Pl *, Arena *, Atom *);
Atom *pl_lasting_term(Pl *, Atom *);
bool pl_list_output(Pl *, Atom *);
PlFrame *pl_variable_frame(Scan *, Atom *);
/* One observation reads a fixed substitution. Only its earlier
 * unnumbered names require a view of the alias classes. */
int pl_compare_variables(Pl *, struct PlVariableOrder **, VarId, VarId);
uint64_t pl_variable_label(Pl *, struct PlVariableOrder **, VarId, uint32_t *);
int pl_compare_active(Pl *, Atom *, Atom *);
static inline Atom *pl_input(Pl *p, Term *goal, PlFrame *f, unsigned i) {
    Term *t = raw_arg(goal, i);
    return pl_tag(t) == VARIABLE ? pl_settle(p, f->slots[pl_variable_id(t)])
                                : pl_frame_atom(p, &p->run.scan->terms, t, f);
}
bool pl_run_primitive(Pl *, const Code *, PlFrame *);
/* A comparison of numbers, or an operation whose arguments are ready. */
static inline bool pl_run_direct(Pl *p, const Code *code, PlFrame *f) {
    return code->op == ARITHMETIC ? pl_frame_arithmetic(p, code->term, f)
                                  : pl_run_primitive(p, code, f);
}
/* A pure prefix can prove that only the last clause remains to be
 * searched, without deciding that clause. Other unfinished calls
 * return -1. Zero and one are completed failure and success. */
enum { PL_TRY_LAST = -2 };
int pl_run_function(Pl *, Pred *, Atom *const *args, Atom ***remaining, const Goal *rest);
int64_t pl_unpaid_function_cost(const Pl *);
bool pl_result_call_due(Pl *, Pred *);
bool pl_alternatives_show(const Pl *, const Goal *rest);
enum { PL_GROUND_LOOK = 32 };
enum { PL_CODE_PREFIX_MAX = 128 };
bool pl_known_ground(Pl *, Atom *, unsigned *left);
bool pl_can_wake(Pl *, Atom *const *inputs, unsigned arity);
bool pl_identical(Pl *, Atom *, Atom *);
size_t pl_sort_active(Pl *, Atom **, size_t, size_t width, bool, bool);
Goal *pl_invoke_clauses(Pl *, Pred *, Atom *, Goal *);
bool pl_project_fact(Pl *, Goal *, Atom *const *, Clause *, bool);
void pl_list_delivered(Pl *, size_t before, size_t retained);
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
bool pl_unifier(Pl *, Atom *, Atom *, CettaCyclePolicy, PlEquation **, size_t *);
bool pl_subsumes(Pl *, Atom *, Atom *);
/* The items in front of REST, or of the empty list. Without ITEMS they are
 * new variables. */
Atom *pl_atom_list(Pl *, Atom *const *items, size_t, Atom *rest);
bool pl_variable_precedes(Pl *, VarId, VarId);
Atom *pl_waiting_for(Pl *, Atom *);
Atom *pl_prepend_waits(Pl *, Atom *, Atom *rest);
bool pl_waits(const Pl *);                      /* something, for any variable */
bool pl_is_awaited(const Pl *, const Atom *v);
bool pl_replace_call(Pl *, const PlCall *, Atom *goal);
extern _Atomic uint64_t pl_arrived;
static inline uint64_t pl_waiting_signals(const Pl *p) {
    return (atomic_load_explicit(&pl_arrived, memory_order_relaxed) | p->run.injected) &
           p->heeded & ~p->run.postponed;
}
/* A cleanup, the setup before it and the goal of sig_atomic/1 are done before a signal
 * is looked at. */
static inline bool pl_signals_wait(const PlControl *r) {
    return r->finishing || r->nesting.atomic || r->enclosed;
}
Goal *pl_look_at_signals(Pl *, Goal *);
int pl_signal_number(const Atom *);
Atom *pl_message_language(Pl *);

/* The profiler. A call has a place, unless its predicate has called itself. */
uint64_t pl_profile_call(Pl *, Name module, Name name, unsigned arity);
void pl_profile_leave(Pl *, uint64_t place, bool success);
void pl_profile_retry(Pl *, uint64_t place);
void pl_profile_at(Pl *, uint64_t place);
/* Another query or thread has the session. */
void pl_profile_switch(Pl *);
/* The thread on whose behalf this runs, or NULL for the main one. An engine belongs to
 * whoever asked it. */
const struct PlTask *pl_running_thread(const Pl *);
/* Whether an interrupt from outside leads to the debugger. */
bool pl_debugs_interrupt(const Pl *);
void pl_debug_interrupt(Pl *, bool);
struct pollfd;
int pl_wait(Pl *, struct pollfd *, size_t, double seconds);
int pl_wait_io(Pl *, struct pollfd *, size_t, double until);
double pl_seconds(void); /* by a clock that nobody sets */
static inline bool pl_alarm_due(const Pl *p) {
    return p->run.deadline && pl_seconds() >= p->run.deadline;
}
static inline double pl_wake_deadline(const Pl *p) {
    double until = p->run.deadline;
    for (const PlControl *r = p->run.lender; r; r = r->lender)
        if (r->deadline && (!until || r->deadline < until))
            until = r->deadline;
    return until;
}
static inline bool pl_waiting_event(const Pl *p) {
    double deadline = pl_wake_deadline(p);
    return pl_waiting_signals(p) || (p->posted && pl_pending_post(p)) ||
           (deadline && pl_seconds() >= deadline);
}
/* GOAL and then the call again, which is marked as one that has asked. */
bool pl_run_before(Pl *, const PlCall *, Atom *goal);
bool pl_run_first(Pl *, const PlCall *, Name goal); /* whatever comes of it */
void pl_wait_again(Pl *, Atom *, bool lasts);
void pl_merge_waiting(Pl *, Atom *input, Atom *output);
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
    Atom *value, **vars; /* a cell and a law have no value, and no slot */
    uint32_t count, first, last, since, level, next;
    size_t goal, slot;
    uint64_t mark, serial; /* its last change, see delay_service.h */
    bool lasts, stays;
} PlWaited;
size_t pl_waited(Pl *, const uint64_t *marks, uint32_t states, PlWaited **);
const size_t *pl_move_waits(Pl *, Delays *to, const uint64_t *marks, uint32_t states,
                              const PlWaited *, size_t, Arena *lasting);
bool pl_marks_residue(const PlWaited *);
size_t pl_delay_bytes(const Delays *);
Atom *pl_copy_waiting(Pl *, Atom *, bool duplicate);
Atom *pl_with_waiting(Pl *, Atom *term, Atom *known);
Atom *pl_waits_of_branch(Pl *, Atom *term);
/* What waited in an earlier state: the goals that have CHANGED since, as they
 * were, by their variables, and otherwise what waits now. */
typedef struct {
    VarId var;
    size_t goal;
    Atom *value;
    const VarId *vars;
    uint32_t count;
} PlPastWait;
typedef struct {
    WakeMark mark;
    PlPastWait *changed;
    size_t count, room;
    PlMap taken;
} PlPast;
void pl_look_back(Pl *, PlPast *, WakeMark mark);
bool pl_ever_awaited(const Pl *, const PlPast *, const Atom *v);
bool pl_next_past_wait(Pl *, PlPast *, const Atom *v, PlPastWait *);
bool pl_is_attribution(const Atom *);

Atom *pl_without_waiting(Pl *, Atom *pair, Atom **list);
Atom *pl_residual_goals(Pl *, Atom *, bool *detached);
Atom *pl_answer_goals(Pl *, Atom *);
Atom *pl_proof_root(Pl *, Atom *);
Atom *pl_answer_support(Pl *, bool printing);
bool pl_distinct_domains(Pl *, const PlCall *);
/* Its answer can depend on the hooks that a unification calls. */
bool pl_tries_unification(Name, unsigned);
Goal *pl_each_argument(Pl *, Goal *, const Code *, Goal *rest);
bool pl_waits_for(Pl *, const Atom *);
Goal *pl_shift_goal(Pl *, Goal *, Atom *ball);
Goal *pl_later_commit(Pl *, Goal *, Atom *call);
Goal *pl_suspension_goal(Pl *, Goal *, Atom *);
void pl_fresh_slots(Scan *, PlFrame *, uint32_t);
void pl_complete_slots(Scan *, PlFrame *);
/* Variables that an operation makes one at a time. It can make a few, or
 * thousands. */
typedef struct {
    PlFrame *frame;
    uint32_t room;
} PlMade;
Atom *pl_new_variable(Pl *, Arena *, PlMade *);
bool pl_next_answer(Pl *, Goal *);
Atom *pl_open_term(Scan *, Atom *);
/* The value of X, a rational term open by one level. */
static inline Atom *pl_value(Pl *p, const Atom *x) {
    Atom *v = pl_scan_resolve(p, x);
    return atom_is_rational_value(v) ? pl_open_term(p->run.scan, v) : v;
}
static inline bool pl_is_open(Pl *p, const Atom *x) {
    return pl_scan_resolve(p, x)->kind == ATOM_VAR;
}
/* VALUE is the atom, or the compound with so many arguments, of this name. */
static inline bool pl_has(const Atom *value, Name name, unsigned arity) {
    const Atom *head = !arity ? value
                       : value->kind == ATOM_EXPR && value->expr.len == arity + 1
                           ? value->expr.elems[0] : NULL;
    return atom_is_symbol((Atom *)head, name);
}
/* The argument I of a compound, counted from 0. */
static inline Atom *pl_part(Pl *p, const Atom *value, unsigned i) {
    return pl_value(p, value->expr.elems[i + 1]);
}
/* The name of an atom or a compound and the number of its arguments, or NULL
 * for anything else. */
Name pl_called(Pl *, const Atom *value, unsigned *arity);
Atom *pl_symbol_atom(Pl *, Name);
/* A term of the program. */
Atom *pl_term_of(Pl *, Name, Atom *const *args, uint32_t);
#define pl_term(p, name, ...)                                                                      \
    pl_term_of(p, name, (Atom *const[]){__VA_ARGS__},                                              \
               sizeof((Atom *const[]){__VA_ARGS__}) / sizeof(Atom *))
/* The most general term with this name and so many arguments. */
Atom *pl_general(Pl *, Name, unsigned arity, PlMade *);
/* A copy of a term that was kept outside the store and can go away there. */
Atom *pl_own_image(Pl *, Atom *);
Atom *pl_indicator_atom(Pl *, Name, unsigned arity);
Atom *pl_owner_atom(Pl *, const Pred *);
/* A walk through the modules that are named before a term, the outermost one
 * first. PAIR is the one that names the latest. At the end VALUE is what comes
 * after them all, or a pair that leads back into itself. */
typedef struct {
    Atom *value, *pair;
    const Atom *before;
    size_t count;
} PlQualified;
static inline PlQualified pl_qualified(Atom *x) {
    return (PlQualified){.value = x};
}
Atom *pl_next_module(Pl *, PlQualified *);
/* X without the modules before it. MODULE becomes the last of them. What is no
 * name before a colon is not of the type TYPE, and the result is NULL. */
Atom *pl_unqualified(Pl *, Atom *x, Name type, Name *module);
Atom *pl_of_module(Pl *, Atom *, Name *module);
/* An indicator with the modules before it. MODULE becomes the last of them. The
 * result is what comes after them, or NULL. */
Atom *pl_read_indicator(Pl *, Atom *x, Name *module, Name *, unsigned *arity);
Pred *pl_indicated(Pl *, Name module, Atom *, bool create);
/* The parts of a declaration that are left to read, in order. */
typedef struct PlDeclared {
    struct PlDeclared *next;
    Atom *part;
    Name module; /* of the qualifiers around it */
    bool listed;
    unsigned char kept; /* of the options that it has been given */
    unsigned short also; /* the declarations that these stand for */
    PlTableLimits limits;
} PlDeclared;
/* Reads the options of `Part as Options`, and leaves Part to be declared. */
bool pl_declared_options(Pl *, PlDeclared *, bool table);
PlDeclared *pl_declared(Pl *, Atom *, Name);
bool pl_next_declared(Pl *, PlDeclared **);
/* NULL stands for the module user. */
static inline Name pl_module_name(Pl *p, const Atom *module) {
    return pl_has(module, "user", 0) ? NULL : pl_symbol_spelling(p, atom_symbol_current_id(module));
}
static inline Atom *pl_module_atom(Pl *p, Name module) {
    return pl_symbol_atom(p, module ? module : "user");
}
/* The answers of a call that finds them all at once, a value for each of its
 * arguments. NULL is the argument itself. */
typedef struct {
    Atom **values;
    size_t count, room;
} PlAnswers;
void pl_answer(Pl *, const PlCall *, PlAnswers *, Atom *, Atom *, Atom *);
void pl_answer_row(const PlCall *, PlAnswers *, Atom *const *);
bool pl_answers(Pl *, const PlCall *, PlAnswers *);
/* The library that defines this predicate is loaded first, and then the call is
 * made again. FALSE if there is none to load. */
bool pl_load_first(Pl *, const PlCall *, Name module, Name, unsigned arity);
/* A value without a syntax of its own is known by its session and a number in
 * it. A record of what else there is to say about it begins with this one. */
typedef struct {
    const CettaStructuralClass *type;
    atomic_size_t holds;
    uint64_t space, id;
} PlOpaque;

/* Only the owning session may follow the target. A copied handle
 * outlives that target as an immutable identity. */
typedef struct PlResourceRef {
    PlOpaque is;
    union {
        struct PlMailbox *box;
        struct PlTask *task;
    };
    size_t internal;
    bool live, thread;
    struct PlResourceRef *pending;
} PlResourceRef;
extern const CettaStructuralClass pl_task_type;

/* A host call owns its input, result and notification. Only its
 * provider runs outside a session turn. No query arena is borrowed. */
typedef struct PlHostRequest {
    PlOpaque is;
    void (*run)(struct PlHostRequest *);
    size_t charge;
    int ready, signal;
    atomic_bool done;
} PlHostRequest;
bool pl_host_slot(Pl *);
bool pl_host_submit(Pl *, PlHostRequest *);
bool pl_host_ready(Pl *, PlHostRequest *);

/* Copy at creation, not when the first request finally arrives. The
 * same fields move with the branch at each change of execution. */
#define PL_FLAG_OPTIONS(X)                                                                        \
    X(local_flags) X(private_settings) X(type_check) X(unicode_atoms) X(text_flags)              \
    X(write_attributes) X(unknown_option) X(dotted_atoms) X(variable_functors) X(table_defaults)  \
    X(needs_order) X(large_ratios_float) X(ratio_room) X(heartbeat) X(pairs_refused)               \
    X(prompts_here)                                                                                \
    X(debug) X(trace) X(iso) X(cycles) X(conversion) X(autoloads) X(gc_thread)                      \
    X(max_integer_size) X(prefer_rationals) X(agc_margin)                                         \
    X(rounding) X(special_floats) X(short_escapes) X(normalize_hook) X(no_quasi_quotations)
#define PL_QUERY_OPTIONS(X)                                                                       \
    PL_FLAG_OPTIONS(X)                                                                            \
    X(requested_stack) X(style) X(source_module) X(typein)
/* An alias may be closed or rebound while its owner is suspended.
 * The handle, unlike the address of a stream, survives that change. */
typedef struct {
    struct PlHandle *in, *out, *user[PL_USUAL];
} PlPorts;
PlPorts pl_capture_ports(const Pl *, bool standard);
void pl_retain_ports(PlPorts *);
void pl_release_ports(PlPorts *);
void pl_exchange_ports(Pl *, PlPorts *, bool save);

typedef struct {
#define FIELD(field) __typeof__(((Pl *)0)->field) field;
    PL_QUERY_OPTIONS(FIELD)
#undef FIELD
    PlPorts ports;
} PlOptions;

PlOptions pl_options(const Pl *, bool from_main);

/* An explicitly retained query has an identity after its last answer.
 * A receiver exists only for the duration of a call that can return a
 * value. A posted value can instead outlive its sender. */
typedef struct PlTask {
    struct PlTask *next, **previous;
    PlResourceRef *reference;
    SymbolId alias;
    Name thread_class;
    double started, cpu, entered, collecting, joined_cpu;
    uint64_t collections, freed, left, steps, joined_steps;
    int64_t last_wall, last_runtime;
    uint64_t id;
    struct PlJob *job;
    struct PlMailbox *mailbox, *replies;
    PlWaiters waiters;
    PlMessage request, delivery, exception;
    PlSignalQueue signals;
    size_t rank;
    int64_t system_id;
    PlStatus status;
    PlOptions options;
    PlStoredTerm answer;
    Arena *receiver;
    /* A logical pull may span many physical turns. Only its caller
     * can receive the next offer, even after the delivery slot empties. */
    uint64_t runner, caller_scope;
    bool abandoned;
    bool busy, last, thread, detached, no_debug;
} PlTask;
bool pl_expect_reply(Pl *, PlTask *, Atom *);
void pl_end_replies(PlTask *);
Atom *pl_task_name(Pl *, PlTask *);
bool pl_schedule_worker(Pl *, PlTask *);
void pl_remove_worker(Pl *, PlTask *);
size_t pl_task_size(bool thread);
bool pl_enter_cpu(Pl *, PlTask *);
bool pl_leave_cpu(Pl *);
PlOptions pl_inherit_options(const Pl *, const PlTask *);
PlTask *pl_task(Pl *, Atom *, bool report);
PlTask *pl_thread(Pl *, Atom *, bool report);
int64_t pl_system_thread_id(void);
bool pl_task_debug(const Pl *, const PlTask *);
void pl_set_task_debug(Pl *, PlTask *, bool);
size_t pl_task_bytes(const Pl *, const PlTask *);
typedef struct {
    const PlControl *run;
    const Arena *heap;
    const Globals *globals;
    size_t limit;
} PlRunStorage;
PlRunStorage pl_task_storage(const Pl *, const PlTask *);
bool pl_task_statistics(Pl *, PlTask *, const PlCall *);
static inline bool pl_task_live(const PlTask *t) {
    return t->request.storage || t->job;
}
void pl_end_task(Pl *, PlTask *);
void pl_destroy_task(Pl *, PlTask *);
void pl_release_pull(Pl *, PlTask *, bool);
bool pl_job_cleanup(const struct PlJob *);
void pl_job_owners(const struct PlJob *, ArenaOwnerVisit, void *);
void pl_retire_job(Pl *, struct PlJob **);

void pl_opaque_retain(void *);
void pl_opaque_release(void *);
/* One holder less. TRUE if this was the last one. */
bool pl_opaque_let_go(void *);
bool pl_opaque_equal(const void *, const void *);
int pl_opaque_order(const void *, const void *);
uint64_t pl_opaque_hash(const void *);
/* The atom of a new one. The record has this SIZE, and zeros after its head. */
Atom *pl_opaque_atom(Pl *, Arena *, const CettaStructuralClass *, size_t size, uint64_t id);
extern const CettaStructuralClass pl_snapshot_type;
static inline bool pl_is_snapshot(const Atom *a) {
    return atom_is_structural(a) && cetta_structural_class(a->ground.ptr) == &pl_snapshot_type;
}
static inline bool pl_is_opaque(const Atom *a) {
    return pl_is_reference(a) || pl_is_stream(a) || pl_is_mailbox(a) || pl_is_task(a) ||
           pl_is_mutex(a) || pl_is_table_handle(a) || pl_is_snapshot(a) || pl_is_library_handle(a);
}
static inline bool pl_is_int64(const Atom *v) {
    return v->kind == ATOM_GROUNDED && v->ground.gkind == GV_INT;
}
static inline bool pl_is_bigint(const Atom *v) {
    return v->kind == ATOM_GROUNDED && v->ground.gkind == GV_BIGINT;
}
static inline bool pl_is_float(const Atom *v) {
    return v->kind == ATOM_GROUNDED && v->ground.gkind == GV_FLOAT;
}
static inline bool pl_is_number(const Atom *v) {
    return pl_is_int64(v) || pl_is_float(v) || pl_is_bigint(v) ||
           (v->kind == ATOM_GROUNDED && v->ground.gkind == GV_RATIONAL);
}
static inline bool pl_is_string(const Atom *v) {
    return v->kind == ATOM_GROUNDED && v->ground.gkind == GV_STRING;
}
bool pl_is_code(const Atom *, uint32_t *);
bool pl_is_character(Pl *, const Atom *, uint32_t *);
/* The character that X names: in the SWI profile its code and a text of one
 * character do so, too. */
bool pl_given_character(Pl *, Atom *x, uint32_t *);
/* What V says of a switch, or -1: true, on and 1, or false, off and 0. */
int pl_truth(const Atom *v);
/* The value of an option of an operation of SWI: this is Name(Value) or
 * Name = Value, and Name is Name(true). NULL with an error for anything else.
 * An operation ignores the names that it does not know. */
Atom *pl_option(Pl *, Atom *option, Name *);
bool pl_switch(Pl *, Atom *x, bool *on);
bool pl_is_compound(Scan *, const Atom *);
bool pl_is_cyclic(Atom *);
Atom *pl_integer_atom(Pl *, int64_t);
Atom *pl_size_atom(Pl *, size_t);
Atom *pl_float_atom(Pl *, double);
/* An atom, or a string. */
Atom *pl_text_atom(Pl *, bool string, const char *, size_t);
/* The list of the codes of the text, or of its characters, before REST or the
 * empty list. */
Atom *pl_text_list(Pl *, CettaText, bool codes, Atom *rest);
/* An atom for text from the system, whose bytes need not be UTF-8. */
Atom *pl_system_atom(Pl *, const char *);
Atom *pl_character_atom(Pl *, uint32_t);
Atom *pl_nullary_atom(Arena *, Atom *name);
/* The compound with this name and these arguments, as a program has it. */
Atom *pl_compose(Pl *, Atom *name, Atom *const *args, uint32_t);
/* X is the compound with this name and N arguments, the ITEMS of a list or
 * new variables. Without arguments it is the name alone. */
bool pl_construct(Pl *, Atom *x, Atom *name, uint64_t n, Atom *items);
/* The N items are those of LIST. */
bool pl_gives_parts(Pl *, Atom *const *items, size_t n, Atom *list);
/* X is this number of things. */
bool pl_gives_count(Pl *, Atom *x, size_t);
/* The natural number X, PL_ANY_COUNT if it is open. One beyond every length is
 * the next smaller number; as an argument that counts it is an error. */
#define PL_ANY_COUNT SIZE_MAX
bool pl_count_argument(Pl *, Atom *x, size_t *);
bool pl_size_argument(Pl *, Atom *x, size_t *);
/* The integer X. SWI has a C int for these arguments. */
bool pl_int_argument(Pl *, Atom *x, int64_t *);
bool pl_system_int(Pl *, Atom *x, int64_t *);
/* The text of an argument. Without a TYPE it is no error to have none. */
bool pl_argument_text(Pl *, Atom *, unsigned allow, Name type, CettaText *);
bool pl_text_octets(Pl *, CettaText, const uint8_t **bytes, size_t *len);
/* The system refuses an operation on this file, for the reason in errno. */
bool pl_refused(Pl *, Name operation, Name type, Atom *file);
/* Whether an operation may change what the whole process shares, or else an error. */
bool pl_may_change_process(Pl *, Name operation, Name type, Atom *culprit);
/* The same as the system takes it, in the scratch space with a zero at its end.
 * A text with the character U+0000 has no such form. */
Name pl_system_text(Pl *, Atom *, unsigned allow, Name type);
Atom *pl_time_atom(Pl *, struct timespec); /* in seconds */
Term *pl_notice_of_addition(Pl *);
bool pl_exit_status(Pl *, Atom *, int64_t *);
/* X is an integer, but a C type has no such number. */
bool pl_unrepresentable(Pl *, Name type, Atom *x);
/* The number that X stands for as an expression, or NULL with an error. */
Atom *pl_evaluated(Pl *, Atom *x);
Atom *pl_frame_evaluated(Pl *, Term *, PlFrame *);
/* The number X as a float. */
bool pl_float_argument(Pl *, Atom *x, Name type, double *);
size_t pl_number_words(Pl *, Atom *);
/* A walk through the items of a list. When there is no further one REST is what
 * ends the list, or the WHOLE of a list that leads back into itself. */
typedef enum { PL_ITEM, PL_LIST_END, PL_LIST_OPEN, PL_NO_LIST } PlListPart;
typedef struct {
    Atom *whole, *rest;
    size_t count; /* so many items came before REST */
    const Atom *before;
} PlListWalk;
static inline PlListWalk pl_walk_list(Atom *list) {
    return (PlListWalk){.whole = list, .rest = list};
}
PlListPart pl_next_item(Pl *, PlListWalk *, Atom **item);
/* What comes after the last item. */
PlListPart pl_list_end(Pl *, PlListWalk *);
/* The value of the next option in a list. NULL at the end, or with an error. */
Atom *pl_next_option(Pl *, PlListWalk *, Atom **option, Name *);
bool pl_takes_options(Name, unsigned arity);
Atom *pl_unknown_options(Pl *, Name, unsigned arity, Atom *const *args);
bool pl_apply_term(Pl *, Name, unsigned, Op, Atom *const *);
Term *pl_fault_culprit(Pl *, Atom *);
bool pl_atom_type(Pl *, Name type, Atom *culprit);
bool pl_atom_domain(Pl *, Name domain, Atom *culprit);
bool pl_atom_existence(Pl *, Name type, Atom *culprit);
bool pl_atom_permission(Pl *, Name operation, Name type, Atom *culprit);
/* Put the WORDS of the system into the error. Without one it is a system error. */
bool pl_due_to(Pl *, Term *why);
bool pl_because(Pl *, Name words);
Tag pl_constructor_category(Scan *, const Atom *);
/* A collection takes along what a cursor, an open collection, a table or
 * its producer keeps outside the goals. */
Atom **pl_collected_roots(Collector *);
void pl_retain_table(struct PlTable *, Arena *);
struct PlProducer *pl_move_producers(Pl *, Arena *);
Term *pl_observe_term(Pl *, Atom *, Atom *);
Term *pl_observe_tuple(Pl *, Term *, PlFrame *);
Term *pl_output_term(Pl *, Atom *, Atom *, bool);

#endif
