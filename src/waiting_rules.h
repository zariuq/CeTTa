#ifndef CETTA_WAITING_RULES_H
#define CETTA_WAITING_RULES_H

#include "rule_memory.h"
#include "space_look.h"

/* ── Rules that wait at a space ─────────────────────────────────────────────
 *
 * A transform that is to fire once it can, (await F), or whenever it can,
 * (whenever F), needs no thread to wait for that.  It is an atom like any other
 * and lies in the waiting list of the space it is about: a space of its own,
 * which ends with that one, so that no rule is ever taken for one of the atoms
 * it waits for.  Who may read there sees which rules wait, and who takes one
 * has cancelled it.
 *
 * One law moves them.  A rule that has come is ready.  Whoever gives it its turn
 * looks whether it can fire.  If it cannot, what it asked stays with the spaces
 * it asked (space_look.h), and whoever changes an answer there makes it ready
 * again (Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.
 * Liveness.ParkedWakeups, regionIndex_noLostWakeup).  To be ready is a hint and
 * no more: the rule looks for itself, and what makes it fire once is that its
 * firing takes the rule in the same step as the atoms it takes. */

struct Space;

typedef struct WaitingRule WaitingRule;
typedef struct WaitingLine WaitingLine;

/* The waiting list of S, made now where S has none.  Its atoms are in UNIVERSE, that
 * of the program whose rules they are: what S holds can be in a store's own. */
struct Space *space_waiting_list(struct Space *s, TermUniverse *universe);
/* The space whose waiting list S is; NULL for every other space. */
struct Space *space_waiting_home(const struct Space *s);
/* What the waiting list LIST holds changes (space_look_tell). */
void space_waiting_told(struct Space *list, AtomId row, int64_t delta);
/* S ends, and with it its waiting list, or it is one. */
void space_waiting_end(struct Space *s);
/* Rules that wait at S keep it although nothing else may reach it, where one of
 * them is ready or may still become so.  Whether one is ready, or else VISIT
 * answers false for a space that one of them has asked. */
bool space_waiting_keeps(const struct Space *s, SpaceLookVisit visit,
                         void *context);

void space_waiting_storage_census(const struct Space *s, CettaStorageCensus *c);

/* ── Their turns ──────────────────────────────────────────────────────────
 *
 * The rules of a program that are ready stand in its line, first the one that has
 * waited longest.  A rule that looks in vain has waited all the while; one that
 * has fired, or been told something new during its turn, begins to wait anew, so
 * none keeps the others from theirs.  Equal rules of a list wait as one. */

/* A rule of UNIVERSE's program is ready. */
bool waiting_rules_ready(const TermUniverse *universe);

/* One rule's turn on this thread, for as long as it looks: it ends once the rule
 * has fired or found nothing.  What follows from a firing is no longer the
 * rule's, which may have its next turn elsewhere meanwhile. */
typedef struct WaitingTurn {
    WaitingRule *rule;           /* NULL once the turn is over */
    struct WaitingTurn *outer;   /* whose turn waits meanwhile */
} WaitingTurn;

/* The first in line of UNIVERSE's rules has its turn; false where none is ready.
 * Asked holding nothing.  What TURN points to stays where it is until the end. */
bool waiting_turn_begin(WaitingTurn *turn, const TermUniverse *universe);
/* Told more than once, it is over the first time. */
void waiting_turn_end(WaitingTurn *turn);
/* The turn on this thread of a rule that waits in LIST. */
WaitingTurn *waiting_turn_of(const struct Space *list);

/* ANNOUNCE is called once for each rule that stands in the line and for each that
 * comes into it, until it is NULL again.  It is called holding the line, so it may
 * wake somebody and no more. */
typedef void (*WaitingAnnounce)(void *context);
void waiting_rules_announce(TermUniverse *universe, WaitingAnnounce announce,
                            void *context);

struct Space *waiting_rule_list(const WaitingRule *rule);
/* The rule itself, as its list stores it. */
AtomId waiting_rule_row(const WaitingRule *rule);
/* What RULE asks in this turn, which begins with nothing asked. */
CettaLook *waiting_rule_look(WaitingRule *rule);
/* What it has fired on and not taken, if it stays. */
RuleMemory *waiting_rule_memory(WaitingRule *rule);
/* RULE's first transform names AT.  Whether that name meant the home of its list
 * and means another space now, so that the rule belongs there. */
bool waiting_rule_moves(WaitingRule *rule, const struct Space *at);
/* RULE is to look again: it has fired, or something it asked has changed. */
void waiting_rule_wake(WaitingRule *rule);
/* UNIVERSE's program ends: its line, for when all the spaces have ended. */
WaitingLine *waiting_rules_leave(TermUniverse *universe);
void waiting_rules_forget(WaitingLine *line);

#endif
