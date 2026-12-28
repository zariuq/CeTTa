#ifndef CETTA_SPACE_LOOK_H
#define CETTA_SPACE_LOOK_H

#include "atom.h"
#include "shared_transition.h"
#include "term_universe.h"

#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

/* ── Looking now and acting later, as one step ──────────────────────────────
 *
 * A step whose reading takes a while, or runs the program's code, holds no
 * space meanwhile.  It leaves with each space what it asks there, and whoever
 * changes an atom one of its questions may meet tells it.  Before it acts it
 * takes every space it read and every space it writes, together, and acts only
 * if it has been told nothing: what it read is then what it would read now, so
 * all of the step happens at this moment
 * (Mettapedia.GSLT.Contracts.MarkedReadCuts, cut_replays_iff).  Otherwise it
 * looks again.  A question may be told of a change that leaves its answer as
 * it was: the step then does some work twice, and is never wrong.
 *
 * A look is one thread's.  What this thread writes while it reads tells the look
 * nothing: a step reads its own writes, as it does alone.  At rest it is told
 * of them, since it is not the step that writes then, and a rule's look always is,
 * but for what its questions write (space_look_question).  Where no other branch
 * can act no look is opened, and each function here is a test of one
 * thread-local pointer. */

struct Space;
struct SharedName;
struct SharedNames;
struct SpaceWatch;
struct CettaClaim;
struct LookRest;
struct WaitingRule;

typedef struct CettaLook {
    struct CettaLook *enclosing;  /* what this look answers is read there too */
    struct SpaceWatch *watches;   /* one for each space it asked, newest first */
    struct SpaceWatch **by_space; /* ... found by the space, once many */
    uint32_t spaces, slots;
    uint32_t covered;             /* the enclosing reader's cover, meanwhile */
    const void *thread;
    struct CettaClaim *claim;     /* what it asks is claimed from here on */
    struct WaitingRule *rule;     /* the rule that is ready once this is told,
                                   * and that keeps no space from ending */
    struct LookRest *rests;       /* what others keep that the rule wants */
    bool goes_on;                 /* the code it is of goes on even once it is told */
    uint64_t began;               /* when it first read, in nanoseconds */
    uint32_t asks;                /* questions of the rule that run now, one within
                                   * another, */
    bool settles;                 /* or what they did in a step is done now */
    bool acted;                   /* they have changed something, */
    bool undoable;                /* in a step that may yet be undone, */
    bool differs;                 /* and a pattern finds other atoms than before, */
    bool differed;                /* ... which one did before that step */
    bool reads;
    bool apart;                   /* the looks around it know nothing of what it
                                   * asks (space_look_count) */
    bool checks;                  /* it only hears what is read, and not what a
                                   * change asks for itself */
    _Atomic bool told;            /* something it read may have changed */
} CettaLook;

/* The calling thread's innermost look that reads now. */
extern _Thread_local CettaLook *cetta_look;
/* Nonzero while a reader runs that has said itself what it asks. */
extern _Thread_local uint32_t cetta_look_covered;
/* How many of the looks that read now only check what an answer rests on. */
extern _Thread_local uint32_t cetta_look_checks;

/* From here to space_look_rest what the thread reads belongs to LOOK, which
 * is all zero at first, and to the looks around it. */
void space_look_read(CettaLook *look);
void space_look_rest(CettaLook *look);
/* LOOK is all zero again, and is told nothing more.  Called holding nothing,
 * since a space may end with the last look at it. */
void space_look_end(CettaLook *look);
/* Allocations held by a quiescent look. Its subjects, its enclosing
 * look and any claims belong to their own owners. */
void space_look_storage_census(const CettaLook *look, CettaStorageCensus *census);

static inline bool space_look_told(const CettaLook *look) {
    return atomic_load_explicit(&look->told, memory_order_acquire);
}

/* Who stops at one of several matches rests on that match, whatever else comes
 * or goes (Mettapedia.GSLT.Core.SpeculativePromotion,
 * presentOnly_sound_of_growthStable).  Such a reader asks in a look APART, set
 * so before it is read, and asks for the match it is given in the looks around
 * it.  Once it finds that there is none, or no more, those looks rest on all that
 * LOOK has asked, and know what it was told. */
void space_look_count(const CettaLook *look);

/* The spaces LOOK has asked, one by one while VISIT answers true: a step
 * holds them all when it asks whether it was told anything. */
typedef bool (*SpaceLookVisit)(void *context, struct Space *space);
bool space_look_each_space(const CettaLook *look, SpaceLookVisit visit,
                           void *context);

/* ── What a rule does itself ────────────────────────────────────────────────
 *
 * A rule that waits rests while everything that kept it from firing is still so.
 * It may be ready again through its own firing, so its look is told of what this
 * thread changes.  What one of its questions changes is another matter: the
 * question knows it, and so does whatever the rule looks at later.  It is news only
 * for a pattern of the rule that had looked before, and only where it is still so
 * once the rule has not fired. */

/* Whether the thread has a rule's turn.  A step of its questions has a look within the
 * rule's. */
bool space_look_of_rule(void);
/* What the thread reads and changes from here on is a question's, of the rule whose
 * turn it has, or the rule's own again. */
void space_look_question(bool runs);
/* The reader that asked PATTERN of S goes on to the next atom it meets.  What the
 * rule's questions have done meanwhile decides what it still finds. */
void space_look_asks_on(const struct Space *s, const Atom *pattern);
static inline void space_look_goes_on(const struct Space *s, const Atom *pattern) {
    if (__builtin_expect(cetta_look != NULL, 0))
        space_look_asks_on(s, pattern);
}
/* The rule has not fired, and what its questions did in a step is done from here
 * on; or that is over, and it STANDS or has not happened. */
void space_look_settle(void);
void space_look_settled(bool stands);

/* ── What a reader asks ─────────────────────────────────────────────────────
 *
 * Asked before the space is read, and under its guard or a guard taken here:
 * whoever writes afterwards finds the question.  A question goes on to every
 * space the links of S reach. */

/* Everything in S. */
void space_look_ask_all(const struct Space *s);
/* The atoms of S that PATTERN, or a part of PATTERN where it is a conjunction
 * or a union, may meet. */
void space_look_ask_matches(const struct Space *s, const Atom *pattern);
/* The atoms of S with LEN elements, the i-th of which COLUMNS[i] of UNIVERSE
 * may meet, or any for CETTA_ATOM_ID_NONE. */
void space_look_ask_columns(const struct Space *s, const TermUniverse *universe,
                            const AtomId *columns, size_t len);
/* The atoms of S that begin with the symbol HEAD, or are HEAD; any atom for
 * SYMBOL_ID_NONE. */
void space_look_ask_head(const struct Space *s, SymbolId head);
/* The equations, declarations and other definitions in S. */
void space_look_ask_definitions(const struct Space *s);
/* What TABLE says of the name with the symbol ID, or of any name for
 * SYMBOL_ID_NONE: which space it stands for among the names branches share or a
 * registry's, or the value of a named state.  A state cell is a table of one
 * nameless entry.  They are read without a guard. */
void space_look_ask_name(const void *table, SymbolId id);

/* The calling thread copies S, which it holds, and will read the copy in its
 * place (Space.stands_for).  From here on the looks that read now know what
 * others change in S, and what is asked of the copy is asked of S as it was
 * when it was copied. */
void space_look_follow(const struct Space *s);

/* What LOOK has asked of spaces, one after another while VISIT answers true: of
 * SUBJECT everything, its definitions, or the atoms that QUESTION may meet. */
typedef enum { SPACE_LOOK_ALL, SPACE_LOOK_DEFINITIONS, SPACE_LOOK_MATCHES } SpaceLookAsked;
typedef bool (*SpaceLookQuestion)(void *context, const struct Space *subject,
                                  SpaceLookAsked asked, const void *question);
bool space_look_each_question(const CettaLook *look, SpaceLookQuestion visit, void *context);
/* Whether PATTERN may meet all that QUESTION may meet, and whether an atom that
 * QUESTION may meet defines something. */
bool space_look_question_within(const void *question, const Atom *pattern);
bool space_look_question_defines(const void *question);
void space_look_question_print(const void *question, FILE *out);

/* A section on S was opened, whose reader asks for everything unless it, or a
 * reader around it, has said what it asks. */
static inline void space_look_reads(const struct Space *s) {
    if (__builtin_expect(cetta_look != NULL, 0) && cetta_look_covered == 0u) {
        cetta_guard_note("asks-for-all");
        space_look_ask_all(s);
    }
}

/* A reader that has said what it asks covers the sections it opens. */
static inline uint32_t space_look_cover(void) {
    if (__builtin_expect(cetta_look == NULL, 1))
        return 0u;
    cetta_look_covered++;
    return 1u;
}

static inline void space_look_uncover(uint32_t *cover) {
    if (__builtin_expect(*cover != 0u, 0))
        cetta_look_covered--;
}

#define CETTA_LOOK_COVER_WHERE(name, said)                                \
    __attribute__((cleanup(space_look_uncover)))                          \
    uint32_t name = (said) ? space_look_cover() : 0u
#define CETTA_LOOK_COVER(name) CETTA_LOOK_COVER_WHERE(name, true)

/* What is asked here is for those who wait for news: said ahead of a reading, by a
 * change, or to plan code.  It is left out while somebody checks what an answer
 * rests on. */
#define CETTA_LOOK_FOR_NEWS(name)                                         \
    CETTA_LOOK_COVER_WHERE(name, __builtin_expect(cetta_look_checks != 0u, 0))

/* ── Claims ─────────────────────────────────────────────────────────────────
 *
 * Under constant news a step that looks again each time would never be done,
 * and one that acts on the world outside cannot do so twice.  Such a step
 * claims what it asks, what it changes and what it takes: whoever would change
 * what it asks waits for it, and so does another claimant that asks what it
 * changes.  Claims stand in a line as they came, each served after those before
 * it that it cannot go along with
 * (Mettapedia.Coordination.Liveness.FairLeaseService, fifo_eventually_done).
 *
 * No step is right because of its claim: whoever goes on tells, as always.  A
 * claim lasts for twice the time that the tries of its step have cost so far,
 * and so for longer each time.
 *
 * To act outside a step is given a turn for all that it is on by then, which
 * lasts for a second at least, whatever it asks after that, and from then on it
 * waits for nobody who could begin again, but only for others that act.  What it
 * has taken it keeps until it is decided or laid aside, since nobody can take the
 * same before or after it.  What it takes later it keeps at once where nobody else
 * does, and otherwise from the moment at which that one keeps it no longer, unless
 * another was before it in the line.  Who only reads what it changes can come before
 * it, and who changes what it has read after it, and it may be waiting outside for one
 * of them: no claim on these can last until the step is over, since nothing tells that
 * wait from work outside which ends by itself.
 *
 * Who holds a guard goes on at once.  In a circle of waiting one goes on too: one
 * that does not wait for what another keeps, and only where all of them do the one
 * that would close it.
 *
 * A rule (waiting_rules.h) does not stay for what another keeps, since that can take
 * long: its turn is over, and so the others at its space have theirs.  It rests as after
 * any look in vain, and looks again once one of those who kept something from it does so
 * no longer. */

typedef struct CettaClaim CettaClaim;

/* The step of LOOK ran in vain, and is to begin again: *CLAIM, NULL at first,
 * is on what LOOK asked, and changes nothing yet.  Where one of its tries has ACTED
 * outside it goes on keeping what it kept, and otherwise it has no turn to do so any
 * more.  False where so little was lost that it is not worth one, or where this was
 * said of LOOK before. */
bool space_claim_again(CettaClaim **claim, CettaLook *look, bool acted);
/* *CLAIM is also on what LOOK has asked and what it will ask. */
void space_claim_look(CettaClaim **claim, CettaLook *look);
/* *CLAIM is also on changing the atoms of S that ATOM may meet, or anything in
 * S for NULL, or the stored atom ID of U.  Whoever TAKES one also asks for it.
 * S can be a step's copy. */
void space_claim_change(CettaClaim **claim, const struct Space *s, const Atom *atom,
                        bool takes);
void space_claim_change_stored(CettaClaim **claim, const struct Space *s,
                               const TermUniverse *u, AtomId id, bool takes);
/* *CLAIM is also on setting the name with the symbol ID in TABLE (space_look_ask_name).
 * Who has asked it before takes it: nobody else sets it until his step is decided. */
void space_claim_change_name(CettaClaim **claim, const void *table, SymbolId id);
/* Whether it is the turn of CLAIM for all it is on. */
bool space_claim_settled(const CettaClaim *claim);
/* Whether somebody stands in the way of CLAIM, be it one that waits for it.  Whoever
 * holds the spaces asks, and again after each wait, since its turn can be over by
 * then: one that has WAITED, or whose turn it is, goes before all but those that act
 * outside. */
bool space_claim_waits(const CettaClaim *claim, bool waited);
/* Stand in line until it is, or until CLAIM is the one of a circle that goes on,
 * holding nothing: who holds something does not wait.  False where CLAIM is not to
 * go on: LOOK, unless it is NULL, was told meanwhile, or the evaluation stops. */
bool space_claim_wait(CettaClaim *claim, CettaLook *look);
/* The same until its step may act outside. */
bool space_claim_act(CettaClaim *claim, CettaLook *look);
/* Stand in line for the name with the symbol ID in TABLE, which *CLAIM takes, whatever the
 * calling thread's look is told meanwhile, and KEEP it until *CLAIM ends.  In a circle
 * another can be keeping it.  False where the evaluation stops. */
bool space_claim_name(CettaClaim **claim, const void *table, SymbolId id, bool keeps);
/* How the match that CLAIM would take stands for a search, which can go on to another
 * one: free, or CLAIMED by somebody for his turn (space_claim_waits), or KEPT by one that
 * has acted outside.  From then on RULE, the look of a rule or NULL, is told once that one
 * keeps nothing any more. */
typedef enum { CETTA_MATCH_FREE, CETTA_MATCH_CLAIMED, CETTA_MATCH_KEPT } CettaMatchStands;
CettaMatchStands space_claim_match(const CettaClaim *claim, bool waited, CettaLook *rule);
/* The same as space_claim_wait for that search, which waits on whatever LOOK is told where
 * the code around it goes on all the same.  One that RESTS looks again, too, once another
 * keeps what it waits for. */
typedef enum {
    CETTA_SEARCH_GOES_ON,         /* and looks again */
    CETTA_SEARCH_ENDS,            /* undecided: whoever looks around it looks again */
    CETTA_SEARCH_STOPS,           /* with the evaluation */
} CettaSearchWait;
CettaSearchWait space_claim_search(CettaClaim *claim, CettaLook *look, bool rests);
/* The step of CLAIM is laid aside, or the calling thread goes on with it. */
void space_claim_aside(CettaClaim *claim, bool aside);
/* What the step of *FROM, which ends, has done outside is another's, a step of the
 * same thread: *TO is also on what *FROM is on, as if it had claimed it then. */
void space_claim_take_over(CettaClaim **to, CettaClaim **from);
void space_claim_end(CettaClaim **claim);

/* Whether anybody may have a claim on SUBJECT, a space or a table of names, or on
 * any. */
bool space_claimed(const void *subject);
bool space_claims_any(void);
/* SECTION, just opened, holds S, and INTO unless it is NULL, for writing, and
 * the atoms that ATOM may meet are about to change there, or one to be TAKEN.
 * Where they are claimed it is opened again when that claim is over.  False where
 * the evaluation stops before that: then nothing is to change. */
bool space_claim_pass(CettaGuardSection *section, struct Space *s,
                      struct Space *into, const Atom *atom, bool takes);
static inline bool space_change_section(CettaGuardSection *section, struct Space *s,
                                        struct Space *into, const Atom *atom,
                                        bool takes) {
    return !CETTA_COORDINATION_ACTIVE() ||
        __builtin_expect(!space_claimed(s) && !(into && space_claimed(into)), 1) ||
        space_claim_pass(section, s, into, atom, takes);
}

/* The same where SECTION, just opened, holds the world, and TABLE is about to say
 * something else of the name with the symbol ID. */
bool space_claim_pass_name(CettaGuardSection *section, const void *table, SymbolId id);

/* ── What a writer tells ────────────────────────────────────────────────────
 *
 * Told while the writer holds the space, before anyone can read the change. */

/* DELTA copies of the atom ID come to S or leave it; DELTA 0: some atoms
 * headed by the symbol ID do; ID CETTA_ATOM_ID_NONE: nobody can say which. */
void space_look_tell(struct Space *s, AtomId id, int64_t delta);
/* The definitions in S change. */
void space_look_tell_definitions(struct Space *s);
/* Whether space_look_tell of an atom that comes to S, or LEAVES it, would say anything
 * to anybody. */
bool space_look_heard(const struct Space *s, bool leaves);
/* Whether somebody may be told of a change of S at all. */
bool space_look_watched(const struct Space *s);
/* Whether a rule that waits (waiting_rules.h) would be told of an atom like PATTERN
 * that comes to S or goes from there. */
bool space_look_awaited(const struct Space *s, const Atom *pattern);
/* S is gone: what was read there stays read. */
void space_look_forget(struct Space *s);
/* TABLE says something else of the name with the symbol ID, or of a name nobody
 * numbers for SYMBOL_ID_NONE. */
void space_look_name_changed(const void *table, SymbolId id);
/* GIVEN is the latest of NAMES.  The caller keeps other givers away; nobody
 * finds the name so before every look that asked it is told. */
void space_look_name_given(struct SharedNames *names,
                           const struct SharedName *given);

#endif
