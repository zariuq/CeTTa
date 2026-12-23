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

/* ── Their turns ────────────────────────────────────────────────────────── */

/* Whether a rule of the process may be ready. */
bool waiting_rules_ready(void);
/* The rule of UNIVERSE that has been ready for longest, whose turn it is on
 * this thread until waiting_rule_done; NULL where none is.  Asked holding
 * nothing. */
WaitingRule *waiting_rule_next(const TermUniverse *universe);
void waiting_rule_done(WaitingRule *rule);
/* The rule whose turn it is on this thread, if it waits in LIST. */
WaitingRule *waiting_rule_turn(const struct Space *list);
struct Space *waiting_rule_list(const WaitingRule *rule);
/* The rule itself, as its list stores it. */
AtomId waiting_rule_row(const WaitingRule *rule);
/* What RULE asks in this turn, which begins with nothing asked. */
CettaLook *waiting_rule_look(WaitingRule *rule);
/* What it has fired on and not taken, if it stays. */
RuleMemory *waiting_rule_memory(WaitingRule *rule);
/* RULE is to look again: it has fired, or something it asked has changed. */
void waiting_rule_wake(WaitingRule *rule);
/* UNIVERSE ends, and all its spaces have ended. */
void waiting_rules_forget(const TermUniverse *universe);

#endif
