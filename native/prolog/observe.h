#ifndef CETTA_PROLOG_OBSERVE_H
#define CETTA_PROLOG_OBSERVE_H

/* Execution-path observation for test builds. Compiling the Prolog sources
 * with CETTA_PROLOG_OBSERVE defined records, for each entered goal, which
 * representation did the work. Otherwise every hook expands to nothing,
 * so an ordinary build carries no observation code.
 *
 * Counts are taken at the call boundaries named below. They count calls,
 * not time. The environment variable CETTA_PROLOG_OBSERVE names a file
 * that receives one JSON object per entered goal and per source load,
 * labelled with the PlEntryKind of internal.h, which includes this file. */

typedef enum {
    PL_SEEN_ATTEMPT,          /* pl_open_parsed or pl_open_scan entered */
    PL_SEEN_ADMITTED,         /* a shared activation was built */
    PL_SEEN_ENTERED,          /* pl_scan_enter installed the first shared goal */
    PL_SEEN_DECLINED,         /* admission or a collection refused; see PlDecline */
    PL_SEEN_CELL_BEGIN,       /* pl_begin: the goal starts on cells */
    PL_SEEN_TRANSFER,         /* pl_import_frames: live state moves to cells */
    PL_SEEN_READOUT,          /* pl_scan_readout: an answer is named in cells */
    /* The two clause counters count the clauses offered to head matching.
     * A shared clause application is a clause taken from a cursor over the
     * argument postings: by a call, a first call supplying fresh locals, a
     * deterministic last call, an output build or a top-level fact scan.
     * It is also a rule applied again while building an output, or a
     * position that a fact predicate's compiled decision index selects
     * for a top-level query the postings do not narrow. A cell head match
     * is one call of pl_match_head. Where both representations select from
     * the same postings the counts are equal. The decision index can offer
     * fewer clauses than the postings, and then the shared count is lower. */
    PL_SEEN_SHARED_CLAUSE,    /* a shared clause application */
    PL_SEEN_CELL_HEAD,        /* pl_match_head */
    PL_SEEN_SHARED_UNIFY,     /* cetta_unify_compounds */
    PL_SEEN_CELL_UNIFY,       /* pl_unify */
    PL_SEEN_SHARED_ROLLBACK,  /* pl_scan_restore */
    PL_SEEN_CELL_ROLLBACK,    /* a retry of a cell choice */
    PL_SEEN_SHARED_COLLECT,   /* cetta_answer_storage_new for a collection */
    PL_SEEN_CELL_COLLECT,     /* a cell collection opened */
    PL_SEEN_SHARED_STEP,      /* a transition whose operands are shared atoms */
    PL_SEEN_CELL_STEP,        /* a transition whose operands are cells */
    PL_SEEN_CONTROL_STEP,     /* a transition with no operands */
    PL_SEEN_FIRST_COMMIT,     /* a first-success commit (once/1 or an entry) */
    PL_SEEN_NESTED_SHARED,    /* a loaded unit's goal stacked as a shared first-answer call */
    PL_SEEN_NESTED_CELL,      /* a loaded unit's goal stacked as a once/1 call on cells */
    PL_SEEN_COMPILED,         /* a clause compiled into the database */
    PL_SEEN_COUNT
} PlSeen;

typedef enum {
    PL_DECLINE_DOMAIN,        /* another symbol table, or not callable */
    PL_DECLINE_UNKNOWN,       /* no predicate, control or shared operation */
    PL_DECLINE_CONTROL,       /* an invalid or oversized control spine */
    PL_DECLINE_REPRESENTATION,/* a value outside ordinary constructor syntax */
    PL_DECLINE_MUTABLE,       /* the SWI profile's whole-goal mutability test */
    PL_DECLINE_AGE,           /* a collection finds a live variable with no age */
    PL_DECLINE_COUNT
} PlDecline;

typedef enum {
    PL_TRANSFER_UNSUPPORTED,  /* an operation with no shared implementation */
    PL_TRANSFER_PRESSURE,     /* storage pressure moves the computation */
    PL_TRANSFER_UNRESOLVED,   /* a meta-call target that is not callable yet */
    PL_TRANSFER_SUFFIX,       /* a generator moves with a following cell primitive */
    PL_TRANSFER_SPELLING,     /* a name with an embedded zero byte */
    PL_TRANSFER_UNDEFINED,    /* an unknown predicate at entry */
    PL_TRANSFER_MUTABLE,      /* a loaded unit's goal that the SWI profile's admission declines */
    PL_TRANSFER_COUNT
} PlTransfer;

#ifdef CETTA_PROLOG_OBSERVE
#include <stdbool.h>
struct PlSession;
struct PlTerm;
struct PlGoal;
struct Atom;
void pl_observe_begin(struct PlSession *, PlEntryKind, struct PlTerm *goal);
void pl_observe_begin_atom(struct PlSession *, PlEntryKind, const struct Atom *goal);
void pl_observe_end(struct PlSession *);
void pl_observe_load(struct PlSession *, bool start);
void pl_observe_count(struct PlSession *, PlSeen);
void pl_observe_decline(struct PlSession *, PlDecline, struct PlTerm *goal);
void pl_observe_transfer(struct PlSession *, PlTransfer, struct PlGoal *);
void pl_observe_call(struct PlSession *, const char *name, unsigned arity);
void pl_observe_mutable(struct PlSession *, struct PlTerm *goal, bool verdict);
void pl_observe_step(struct PlSession *, struct PlGoal *);
void pl_observe_free(struct PlSession *);
#define PL_OBSERVE(p, seen) pl_observe_count(p, seen)
#define PL_OBSERVE_BEGIN(p, kind, goal) pl_observe_begin(p, kind, goal)
#define PL_OBSERVE_BEGIN_ATOM(p, kind, goal) pl_observe_begin_atom(p, kind, goal)
#define PL_OBSERVE_END(p) pl_observe_end(p)
#define PL_OBSERVE_LOAD(p, start) pl_observe_load(p, start)
#define PL_OBSERVE_DECLINE(p, why, goal) pl_observe_decline(p, why, goal)
#define PL_OBSERVE_TRANSFER(p, why, goal) pl_observe_transfer(p, why, goal)
#define PL_OBSERVE_CALL(p, name, arity) pl_observe_call(p, name, arity)
#define PL_OBSERVE_MUTABLE(p, goal, verdict) pl_observe_mutable(p, goal, verdict)
#define PL_OBSERVE_STEP(p, goal) pl_observe_step(p, goal)
#define PL_OBSERVE_FREE(p) pl_observe_free(p)
#else
#define PL_OBSERVE(p, seen) ((void)0)
#define PL_OBSERVE_BEGIN(p, kind, goal) ((void)0)
#define PL_OBSERVE_BEGIN_ATOM(p, kind, goal) ((void)0)
#define PL_OBSERVE_END(p) ((void)0)
#define PL_OBSERVE_LOAD(p, start) ((void)0)
#define PL_OBSERVE_DECLINE(p, why, goal) ((void)0)
#define PL_OBSERVE_TRANSFER(p, why, goal) ((void)0)
#define PL_OBSERVE_CALL(p, name, arity) ((void)0)
#define PL_OBSERVE_MUTABLE(p, goal, verdict) ((void)0)
#define PL_OBSERVE_STEP(p, goal) ((void)0)
#define PL_OBSERVE_FREE(p) ((void)0)
#endif

#endif
