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

/* Somebody's place where many stand: the first of them has waited longest, and so
 * has each of those who stand behind it, longer than who stands behind them. */
typedef struct WaitingPlace {
    uint64_t since;              /* its number: who has waited longer has less */
    struct WaitingPlace *behind; /* the first of those who stand behind it, */
    struct WaitingPlace *beside; /* the next who stands behind the same, */
    struct WaitingPlace **at;    /* and who points here; NULL: it stands nowhere */
} WaitingPlace;

/* What is to be done in place of a rule's turn, by whoever is free.  FORM is asked for
 * the form of the program that does it, made in ARENA or kept with the work, NULL where
 * memory is short.  DROP is told that this is done, or that the program has ended
 * before. */
typedef struct WaitingWork {
    WaitingPlace place;          /* first, with the number of the rule's turn */
    Atom *(*form)(struct WaitingWork *work, Arena *arena, TermUniverse *universe);
    void (*drop)(struct WaitingWork *work);
} WaitingWork;

/* The waiting list of S, made now where S has none.  Its atoms are in UNIVERSE, that
 * of the program whose rules they are: what S holds can be in a store's own. */
struct Space *space_waiting_list(struct Space *s, TermUniverse *universe);
/* The space whose waiting list S is; NULL for every other space. */
struct Space *space_waiting_home(const struct Space *s);
/* What the waiting list LIST holds changes (space_look_tell).  False: nothing has left for
 * good yet, since the list is held. */
bool space_waiting_told(struct Space *list, AtomId row, int64_t delta);
/* As long as LIST is held, a rule that leaves it can come back as the one it was, with its
 * place in the line and what it has fired on. */
void space_waiting_hold(struct Space *list, bool held);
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
 * Who has waited longest has its turn first.  A rule that looks in vain has waited
 * all the while; one that has fired, or been told something new during its turn,
 * begins to wait anew, so none keeps the others from theirs.  Equal rules of a
 * list wait as one.
 *
 * On several threads the turns of a list keep that order as those of readers and
 * writers who queue for one thing: rules that take nothing look together, any
 * other looks alone, and nobody passes who has waited longer.  So a rule sees every
 * atom that came while it waited and that nobody before it has taken.  On one thread
 * the same rule is given what one atom makes ready.  On several a rule that looks when
 * the atom comes can take it before an older one that is told of it then has its turn
 * (Mettapedia.GSLT.Coordination.Notification.WaitingLine, Controls.change_before_look,
 * told_in_two_acts, place_lost).  Rules of different lists look at once, and what
 * follows from a firing keeps nobody. */

/* A rule of UNIVERSE's program is ready. */
bool waiting_rules_ready(const TermUniverse *universe);

/* One rule's turn on this thread, for as long as it looks: it ends once the rule
 * has fired or found nothing.  What follows from a firing is no longer the
 * rule's, which may have its next turn elsewhere meanwhile. */
typedef struct WaitingTurn {
    WaitingRule *rule;           /* NULL once the turn is over */
    WaitingWork *work;           /* or what is to be done in place of a turn */
    uint64_t since;              /* the number it was given with */
    struct WaitingTurn *outer;   /* whose turn waits meanwhile */
} WaitingTurn;

/* The first in line of UNIVERSE's rules has its turn, or somebody takes the work that
 * stands before it; false where nothing is ready.  Asked holding nothing.  What TURN
 * points to stays where it is until the end. */
bool waiting_turn_begin(WaitingTurn *turn, const TermUniverse *universe);
/* WORK stands in the line of UNIVERSE's rules until somebody takes it, */
void waiting_work_stand(WaitingWork *work, TermUniverse *universe);
/* or does not stand there any longer. */
void waiting_work_leave(WaitingWork *work, TermUniverse *universe);
/* Told more than once, it is over the first time. */
void waiting_turn_end(WaitingTurn *turn);
/* The rule whose TURN it is changes nothing but its list when it fires: it looks
 * together with others that do not. */
void waiting_turn_shares(WaitingTurn *turn);
/* What looks on this thread waits for something outside: the others of its list
 * go ahead. */
void waiting_turn_aside(void);
/* The turn on this thread of a rule that waits in LIST. */
WaitingTurn *waiting_turn_of(const struct Space *list);

/* ANNOUNCE is called once for each turn that can be given now and for each that can
 * be given later, until it is NULL again.  It is called holding the line, so it may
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
/* Until this is called with NULL, whatever rule this thread brings to LIST names the home
 * of LIST.  One that comes there in another way, put there by hand, stays in that list, as
 * long as no turn finds that it names that home. */
void waiting_rules_left_at(const struct Space *list);
/* The same of the rule ROW of the list of HOME, which a transaction has brought there. */
void waiting_rule_left(struct Space *home, AtomId row);
/* RULE is to look again: it has fired, or something it asked has changed. */
void waiting_rule_wake(WaitingRule *rule);
/* UNIVERSE's program ends, and none of its rules has another turn.  A list that is
 * still there is a space like any other from now on. */
void waiting_rules_end(TermUniverse *universe);

#endif
