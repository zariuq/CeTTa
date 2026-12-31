#ifndef CETTA_DELAY_SERVICE_H
#define CETTA_DELAY_SERVICE_H

#include "atom.h"
#include "integer_laws.h"
#include "integer_set.h"
#include "match.h"

#include <stdbool.h>
#include <stdint.h>

/*
 * A machine branch's delayed goals (ConstraintPropagation, "A
 * dependency-and-suspension service").  A goal is suspended on unbound
 * variables; binding any of them wakes it, once, onto the woken queue, and
 * the machine runs the woken goals before its next step.  Goals are the
 * clients': the service stores a client's goal term and the variables it
 * waits on, and never reads the term.
 *
 * Every change is recorded with the binding trail's position at the time,
 * so rolling the bindings back to a mark rolls the service back with them:
 * bindings, suspended goals and woken goals are one state with one history
 * (rollback_exec; split_logs_keep_stale_wakeups is what a separate history
 * would leave behind).  A branch with no suspended goal has no service and
 * pays nothing (bind_unwatched).
 *
 * What is known about a variable is kept in the same table: a cell, with the
 * set of integers that it can still be. Such knowledge only grows. Whoever
 * waits for a variable names its views, the changes that matter to it, and
 * nobody else is woken.
 *
 * A law about integers is a record as well. It names every variable that it
 * reads, also those that never wake it, so it is copied and kept with all that
 * belongs to it. Between two calls of the service every law rests.
 */

/* The position of a change in the history of the client. */
typedef uint64_t CettaDelayMark;

typedef enum {
    /* PeTTa's delayed goals, as Prolog goal terms: CLP(FD) constraints
     * CeTTa decides itself (petta_clpfd.h), and the residual goals of one
     * connected component of SWI-Prolog's delayed goals and attributes
     * (petta_libpl). */
    CETTA_DELAY_CLIENT_PROLOG = 1,
    CETTA_DELAY_CLIENT_TMETTA = 2,
    CETTA_DELAY_CLIENT_SPACE = 3,  /* a source and the epoch observed there */
    CETTA_DELAY_CLIENT_SET = 4,    /* the service itself: a cell, */
    CETTA_DELAY_CLIENT_LAW = 5,    /* and a law about cells */
} CettaDelayClient;

/* What can happen to a variable. Outside the solver only the first counts:
 * the client has bound it. The others are for those who take part in the
 * propagation, and are told when the cell has met a new set. If there is a cell,
 * they hear of a value from it. */
enum {
    CETTA_SEES_BINDING = 1,
    CETTA_SEES_LOW = 2,   /* the least possible value is a greater one */
    CETTA_SEES_HIGH = 4,  /* the greatest one is less */
    CETTA_SEES_ANY = 8,   /* some value is no longer possible */
    CETTA_SEES_ONE = 16,  /* one value is left */
    CETTA_SEES_SAME = 32, /* it has become the same as another variable */
};

typedef struct {
    CettaDelayClient client;
    /* Owned by the service. */
    union {
        Atom *goal;                 /* the client's goal */
        const CettaIntegerSet *set; /* of a cell, which has one variable */
        const struct CettaDelayLaw *law;
    };
    /* The variables it reads. A goal wakes at the changes that it sees. */
    VarId *vars;
    size_t var_len;
    uint8_t views;
    /* Suspended, and not yet woken. */
    bool suspended;
    /* A child starts with the parent's active occurrences. A new
     * suspension or a replacement in the child belongs to its proof. */
    bool inherited;
    CettaDelayMark since; /* the mark of its last change */
    /* A later change has a greater number. Copies and projections keep it. */
    uint64_t serial;
} CettaDelayGoal;

typedef struct CettaDelayService CettaDelayService;

typedef enum {
    CETTA_DELAY_SYNC_READY,
    CETTA_DELAY_SYNC_FAILED,
    CETTA_DELAY_SYNC_RAISED,
    CETTA_DELAY_SYNC_CAPACITY,
} CettaDelaySyncStatus;

/* One retained solver client belongs to the branch, alongside ordinary
 * delayed goals. Its history uses the binding trail's marks. clone() copies
 * current state into an independent owner with a fresh history; rollback,
 * commit and rebase follow the same protocol as the goal table.
 *
 * A watched native write queues work through bound(). sync() drains that
 * work against the native bindings and publishes only its consequences in
 * delta. READY is quiescent; FAILED is logical inconsistency; RAISED carries
 * the exact exception. Native allocation/protocol failure is separate.
 *
 * roots() visits owned native terms needed by current and rewindable state.
 * goals() materializes current conditional goals only at an observation or
 * foreign boundary. Those views live until the next client operation. They
 * use the same variable identities as native bindings, without transferring
 * a mutable solver handle to a sibling. A client may not reenter this
 * service from its callbacks. */
typedef struct {
    CettaDelayClient client;
    void *(*clone)(const void *state);
    void (*free)(void *state);
    /* Release engine-local handles while retaining exact current and
     * rewindable states. Called by the owning thread before worker clones. */
    bool (*detach)(void *state);
    bool (*frontier)(void *state, const uint32_t *kept, uint32_t count);
    void (*rollback)(void *state, uint32_t mark);
    void (*commit)(void *state);
    void (*rebase)(void *state, const uint32_t *kept, uint32_t count);
    bool (*watches)(const void *state, VarId var);
    bool (*bound)(void *state, uint32_t mark, VarId var);
    bool (*withdraw)(void *state, uint32_t mark, VarId var);
    bool (*reset)(void *state, uint32_t mark);
    bool (*pending)(const void *state);
    CettaDelaySyncStatus (*sync)(void *state, uint32_t mark, const Bindings *bindings,
                                 Arena *arena, Bindings *delta, Atom **raised);
    bool (*roots)(const void *state,
                   bool (*visit)(void *context, Atom *root), void *context);
    bool (*goals)(const void *state,
                   bool (*visit)(void *context, const CettaDelayGoal *goal),
                   void *context);
} CettaDelayOwnerOps;

/* Ownership transfers on success only. Installing over an existing owner
 * is refused; replacement must be an explicit client history operation. */
bool cetta_delay_owner_install(CettaDelayService *service,
                               const CettaDelayOwnerOps *ops, void *state);
void *cetta_delay_owner(const CettaDelayService *service, CettaDelayClient client);
bool cetta_delay_holds(const CettaDelayService *service);
bool cetta_delay_owner_detach(const CettaDelayService *service);
bool cetta_delay_owner_frontier(const CettaDelayService *service,
                                const uint32_t *kept, uint32_t count);
bool cetta_delay_owner_pending(const CettaDelayService *service);
CettaDelaySyncStatus cetta_delay_owner_sync(
    CettaDelayService *service, uint32_t mark, const Bindings *bindings, Arena *arena,
    Bindings *delta, Atom **raised);
bool cetta_delay_visit_owned_roots(
    const CettaDelayService *service,
    bool (*visit)(void *context, Atom *root), void *context);
/* Export retained conditional goals into the ordinary table at an explicit
 * foreign/answer boundary, then reset the client's current solver epoch.
 * The old epoch remains rewindable until the shared history commits it. */
bool cetta_delay_materialize(CettaDelayService *service, CettaDelayMark mark);

/* What a caller that keeps delayed goals hands a foreign call: its service,
 * NULL while it holds none.  A caller that keeps none passes no view. */
typedef struct {
    const CettaDelayService *service;
    /* Acquire a branch-owned service only when a client needs it. The mark
     * callback reserves an actual binding-history barrier before mutation. */
    CettaDelayService *(*acquire)(void *context);
    uint32_t (*mark)(void *context);
    void *context;
} CettaDelayView;

CettaDelayService *cetta_delay_service_new(void);
/* Inspect native storage without waking goals or invoking solver operations.
 * A retained opaque solver owner leaves the census explicitly incomplete. */
void cetta_delay_service_storage_census(
    const CettaDelayService *service, CettaStorageCensus *census);
void cetta_delay_service_free(CettaDelayService *service);
/* A branch's own copy: the same goals and queue, a fresh history. */
CettaDelayService *cetta_delay_service_clone(const CettaDelayService *service);

/* Whether any goal waits on any variable: the unwatched path's one test. */
bool cetta_delay_watching(const CettaDelayService *service);
bool cetta_delay_serialized(const CettaDelayService *service);
/* Whether some goal waits until VAR is bound from outside. */
bool cetta_delay_watches(const CettaDelayService *service, VarId var);
/* Whether anything waits for VAR or is known about it. */
bool cetta_delay_concerns(const CettaDelayService *service, VarId var);
/* On an already substituted term, does the service hold anything on any
 * of its variables? False return means the observation failed. */
bool cetta_delay_touches(const CettaDelayService *service, const Atom *term,
                         bool *touches);

/* Suspend `goal` on `vars`, or queue it at once when one of them is
 * already bound (`bound_now`; ConstraintPropagation.table_suspend_bound);
 * `trail_mark` is the binding trail's position of the snapshot taken for
 * this change. */
bool cetta_delay_suspend(CettaDelayService *service, CettaDelayMark trail_mark,
                         CettaDelayClient client, Atom *goal,
                         const VarId *vars, size_t var_len,
                         bool bound_now);
/* The same for a goal that takes part in the propagation. It wakes, once, at
 * a change that is among VIEWS. */
bool cetta_delay_observe(CettaDelayService *service, CettaDelayMark mark,
                         CettaDelayClient client, Atom *goal,
                         const VarId *vars, size_t var_len, unsigned views);
/* `var` was bound: every goal suspended on it moves to the woken queue, in
 * the order they were suspended, and leaves the index of every variable it
 * waited on, so it is woken once (table_bind_wakes, table_bind_wf).
 * If VAR has a cell, the cell takes its own place in this order, unless VALUE
 * is the one value that is left in it. A value that is not told is NULL. */
bool cetta_delay_bound(CettaDelayService *service, CettaDelayMark trail_mark,
                       VarId var, const Atom *value);

/* ---- What is known about a variable ---- */

/* The integers that VAR can still be, or NULL if it has no cell. */
const CettaIntegerSet *cetta_delay_known(const CettaDelayService *service, VarId var);
typedef enum {
    CETTA_SETTLED,       /* nobody has anything to add */
    CETTA_CONTRADICTION, /* no value is left for some variable */
    CETTA_NO_INTEGER,    /* something is no integer that has to be one */
    CETTA_NO_EXPRESSION, /* something is no expression over integers */
    CETTA_NO_MEMORY,
} CettaSettled;
/* VAR is one of SET. It gets a cell if it has none. Unless this gives
 * CETTA_SETTLED the branch has failed, and the service waits for the rollback. */
CettaSettled cetta_delay_tell(CettaDelayService *service, CettaDelayMark mark, VarId var,
                              const CettaIntegerSet *set);
/* The turn of a cell that was taken from the queue: VAR now stands for VALUE,
 * an integer or another variable, which then has the knowledge of both. */
CettaSettled cetta_delay_meet(CettaDelayService *service, CettaDelayMark mark, VarId var,
                              const Atom *value);
/* The same in two parts, for an integer that is to have its turn after other
 * goals. The cell has it at once, but a law about VAR that still has an unknown
 * hears of it when VAR is announced, or all laws do so if nobody has the name
 * any more (VAR_ID_NONE). If the first part does not give CETTA_SETTLED, the cell
 * knows what it knew before. */
CettaSettled cetta_delay_note(CettaDelayService *service, CettaDelayMark mark, VarId var, const Atom *value);
CettaSettled cetta_delay_announce(CettaDelayService *service, CettaDelayMark mark, VarId var);
/* So many laws and other goals read what is known about VAR. One that looks at
 * all distinct unknowns together counts twice. */
size_t cetta_delay_degree(const CettaDelayService *service, VarId var);
/* The variable that a search takes next: the first one, one with the fewest
 * values, of these one with the highest degree, or one with the least lowest or
 * the greatest highest value. Among equals it is the first. COUNT if there is none. */
typedef enum { CETTA_FIRST, CETTA_FEWEST, CETTA_FEWEST_BUSIEST, CETTA_LOWEST, CETTA_HIGHEST } CettaDelayChoice;
size_t cetta_delay_choose(const CettaDelayService *service, CettaIntegers *, CettaDelayChoice by,
                          const VarId *vars, size_t count);
/* The relation holds between the two expressions. The CULPRIT is what stands
 * in the way of reading them. */
CettaSettled cetta_delay_post(CettaDelayService *service, CettaDelayMark mark, const CettaLawTerms *,
                              CettaRelation, Atom *left, Atom *right, Atom **culprit);
/* The same for a relation that the client has read, and whose variables it can
 * have renamed since. */
CettaSettled cetta_delay_enter(CettaDelayService *service, CettaDelayMark mark, const CettaReading *);
/* What follows at present if the laws of READING hold. They do not stay. */
CettaSettled cetta_delay_consider(CettaDelayService *service, CettaDelayMark mark, const CettaReading *);
/* A client with propagators of its own holds the laws while one of them runs.
 * What it tells is known at once, and wakes others, but no law has a turn
 * before the client lets them go. A long run can come in slices of so many
 * LOOKS: as long as something is pending, settle goes on with it. */
void cetta_delay_set_slice(CettaDelayService *service, size_t looks);
/* A formula can become relations with unknowns of their own. FRESH gives a
 * variable for each of these. NULL: any new name. */
void cetta_delay_set_client(CettaDelayService *service, VarId (*fresh)(void *client), void *client);
bool cetta_delay_hold(CettaDelayService *service, CettaDelayMark mark);
CettaSettled cetta_delay_settle(CettaDelayService *service, CettaDelayMark mark);
bool cetta_delay_is_held(const CettaDelayService *service);
bool cetta_delay_is_pending(const CettaDelayService *service);
/* No queue has anything for a law or for the client, and nobody holds the laws. */
bool cetta_delay_is_at_rest(const CettaDelayService *service);
/* The same without the last part. */
bool cetta_delay_is_idle(const CettaDelayService *service);
/* What the propagation has found for the client to bind, one after the other:
 * VAR has one value left, which lives as long as the cell, or it is the same
 * as the variable OTHER. False when nothing is left, and for no other reason. */
typedef struct {
    VarId var, other;
    CettaEnd value;
    bool same;
} CettaDelayFound;
bool cetta_delay_take_found(CettaDelayService *service, CettaDelayMark mark, CettaDelayFound *found);
/* Laws from elsewhere. They have a turn only if they are NEWS here. They have
 * none if they were at rest with all that they read, and this is here as well. */
bool cetta_delay_add_laws(CettaDelayService *service, CettaDelayMark mark, const CettaReading *reading, bool news);
/* The law of GOAL about those of its variables that have no value yet. The one
 * at the place I was at FROM[I], for which there is room for all of them. */
bool cetta_delay_law(const CettaDelayService *service, const CettaDelayGoal *goal, CettaIntegers *, CettaLaw *,
                     size_t *from);
/* Whether a goal of this service is a cell that adds nothing to the others: its
 * variable has its value, or it only knows that this is an integer and another
 * goal says so too. */
bool cetta_delay_adds_nothing(const CettaDelayService *service, const CettaDelayGoal *goal);
/* What a cell or a law says, as a term that can be read again: X in 1..3, or
 * 2*Y #= X. NULL: no memory. */
Atom *cetta_delay_statement(const CettaDelayService *service, const CettaDelayGoal *goal,
                            CettaIntegers *, const CettaLawTerms *);
/* A change short of binding. Wake only the selected indexed goals,
 * in suspension order. Other observers keep their places. The selector
 * borrows an occurrence during this call and must not edit the service.
 * A retained solver owns its own notifications and is unaffected. */
typedef bool (*CettaDelaySelect)(void *context, const CettaDelayGoal *goal);
bool cetta_delay_notify(CettaDelayService *service, CettaDelayMark trail_mark, VarId var,
                        CettaDelaySelect select, void *context);
/* Withdraw every goal suspended on `var` without waking it: a client that
 * carried those goals into a call has replaced them with the call's own
 * delayed goals. */
bool cetta_delay_withdraw(CettaDelayService *service, CettaDelayMark trail_mark,
                          VarId var);
/* The same for what is known only: the cell of VAR and the laws that read it. */
bool cetta_delay_forget(CettaDelayService *service, CettaDelayMark mark, VarId var);
/* Remove this variable from each suspended goal's watch set. Goals
 * with another watch retain their original queue order. Losing the
 * last watch withdraws a goal without running it. */
bool cetta_delay_unwatch(CettaDelayService *service, CettaDelayMark trail_mark,
                         VarId var);
/* Change the payload of one suspended goal without changing its
 * position or dependencies. NULL withdraws that occurrence. CURRENT
 * is borrowed from cetta_delay_goals_on for VAR on the unchanged
 * service. A retained client's private entries cannot be revised. */
bool cetta_delay_revise(CettaDelayService *service, CettaDelayMark trail_mark, VarId var,
                        const CettaDelayGoal *current, Atom *payload);
/* Take the oldest woken goal; false when the queue is empty. */
bool cetta_delay_take_woken(CettaDelayService *service, CettaDelayMark trail_mark,
                            CettaDelayGoal *goal);
bool cetta_delay_has_woken(const CettaDelayService *service);
size_t cetta_delay_queued(const CettaDelayService *service);

/* Undo every change recorded at or after `trail_mark`. */
void cetta_delay_rollback(CettaDelayService *service, CettaDelayMark trail_mark);
/* The binding trail was committed: no change so far can be undone. */
void cetta_delay_commit(CettaDelayService *service);
/* The binding trail was compacted to the checkpoints `kept` (ascending, no
 * repeats), checkpoint `kept[i]` becoming position `i`: a change recorded
 * at mark `t` is now recorded at the last kept checkpoint at or before `t`,
 * so rolling back to a kept checkpoint undoes what it undid before
 * (rollback_rebase), and a change before every kept checkpoint can no
 * longer be undone. */
void cetta_delay_rebase(CettaDelayService *service, const uint32_t *kept,
                        uint32_t kept_len);
/* Visit each goal that has a change recorded after MARK, in the order in which
 * they were suspended: as it is now, and as it was THEN, or NULL if it did not
 * wait at that time. */
typedef bool (*CettaDelayChangeVisit)(void *context, const CettaDelayGoal *now,
                                      const CettaDelayGoal *then);
bool cetta_delay_visit_changes(const CettaDelayService *service, CettaDelayMark mark,
                               CettaDelayChangeVisit visit, void *context);
/* The states at MARKS, which do not descend, are numbered from 0 on, and the
 * last one has every change so far. A goal can be another VERSION in a later
 * state, with another payload or fewer variables. Visit each version that
 * some state sees suspended, with the first and the last such state: the
 * goals in the order in which they were suspended, INDEX telling them apart,
 * and the versions of one goal in the order of the states. */
typedef bool (*CettaDelayVersionVisit)(void *context, size_t index, const CettaDelayGoal *goal,
                                       uint32_t first, uint32_t last);
bool cetta_delay_visit_versions(const CettaDelayService *service, const CettaDelayMark *marks,
                                uint32_t count, CettaDelayVersionVisit visit, void *context);
/* A new service that has the same goals in each of these states, in the same
 * order. The number of a state is now its mark, and what no state sees is not
 * there. CHOOSE is asked in the order of the visit above. It can give VERSION
 * another payload and other names for its variables, which it owns. A
 * variable of a law that has a value in every state gets VAR_ID_NONE: the law
 * has that number instead, and needs no cell for it. Without approval this
 * version is left out, and no later one of the same goal must be approved.
 * NULL when memory ran out, when a client keeps goals of its own here, or
 * while the service is not idle, as it must be in all of the states. */
typedef bool (*CettaDelayVersionChoice)(void *context, size_t index, CettaDelayGoal *version,
                                        uint32_t first, uint32_t last);
CettaDelayService *cetta_delay_service_project(const CettaDelayService *service,
                                               const CettaDelayMark *marks, uint32_t count,
                                               CettaDelayVersionChoice choose, void *context);
/* The memory in use. */
size_t cetta_delay_service_bytes(const CettaDelayService *service);
/* Visit every goal still to run, suspended or woken and not yet taken: the
 * variables they read must keep their bindings. */
bool cetta_delay_visit_live(const CettaDelayService *service,
                            bool (*visit)(void *context,
                                          const CettaDelayGoal *goal),
                            void *context);
/* The goals suspended on `vars` or, through their variables, on any goal
 * already reached, in the order they were suspended: what a copy of a term
 * over `vars` copies with it.  `*goals` is a malloc'd array (NULL when there
 * is none) of `*count` goals; false when memory ran out. */
bool cetta_delay_reach(const CettaDelayService *service, const VarId *vars,
                       uint32_t var_len, const CettaDelayGoal ***goals,
                       uint32_t *count);
/* An answer carries the same closure, with one additional root for
 * each local obligation. A constant projection can still be open.
 * The ownership and ordering are the same as for cetta_delay_reach. */
bool cetta_delay_answer_goals(const CettaDelayService *service, const VarId *vars,
                              uint32_t var_len, const CettaDelayGoal ***goals,
                              uint32_t *count);

/* The live goals suspended on `var`, for a client that must carry them into
 * a foreign call; returns the total count, writing up to capacity entries.
 * UINT32_MAX signals failed retained-goal materialization or overflow. */
uint32_t cetta_delay_goals_on(const CettaDelayService *service, VarId var,
                              const CettaDelayGoal **goals,
                              uint32_t capacity);

#endif /* CETTA_DELAY_SERVICE_H */
