#ifndef CETTA_RULE_MEMORY_H
#define CETTA_RULE_MEMORY_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "space.h"
#include "storage_census.h"

/* ── What a rule that stays has fired on ────────────────────────────────────
 *
 * What a firing takes it cannot take again.  One that only reads leaves all as
 * it was, and (whenever F) would find the same for ever.  So such a rule
 * remembers: it fires once for each choice of stored atoms, and forgets a choice
 * when it looks and does not find it.  Messages that say the same are still
 * two; and a condition that has ended, and holds once more, is met anew.
 * (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.
 * PropagationHistory has the choice of atoms as the key of a firing.)
 *
 * A space does not tell equal atoms apart, but they can be counted.  Its copies
 * of an atom that a rule remembers are numbered in the order they come, and of
 * several that are equal the oldest is the one that leaves, for nobody can say
 * which it was. */

/* What a read of a match can have chosen, for a space can store equal atoms under
 * several names: HERE atoms of SPACE that are stored as ID. */
typedef struct {
    Space *space;
    AtomId id;
    uint64_t here;
} RuleReading;

typedef struct {
    RuleReading *items;
    size_t len, cap;
    uint64_t here;                /* all of them */
    SpaceReadToken token;         /* of the space, when they were counted */
} RuleRead;

typedef struct {
    TermUniverse *universe;       /* stores what a firing has found out */
    AtomId rule;                  /* the rule itself, as its list stores it */
    struct RuleFiring **slots;
    size_t len, cap;
    struct RuleFiring *tried;     /* has not happened yet */
    uint64_t looks, matches;      /* how many there have been */
    uint64_t turn;                /* the first look of this turn, */
    uint64_t gone;                /* and how many copies had left before it */
    RuleRead *reads;              /* of the match, that of the rule itself first */
    uint32_t read_cap;
    uint32_t arm;                 /* the alternative it tries */
} RuleMemory;

/* The rule has its turn. */
void rule_memory_turn(RuleMemory *memory);
/* The turn has gone through everything there is, and so what it has not met has
 * ended.  Whether something that it has met has ended since: an atom like the one
 * that has left may be there. */
bool rule_memory_looked(RuleMemory *memory);
/* The search for matches begins, or begins again. */
void rule_memory_look(RuleMemory *memory);
/* The next match is tried; what is new of it stays so however many answers it
 * has. */
void rule_memory_match(RuleMemory *memory);
/* The read AT of the match, counted from 0, has chosen ATOM in SPACE; the first is
 * that of the rule itself.  Those that are equal to it are to be counted now, one
 * by one (rule_memory_copy), unless the answer is NULL: then they are counted, and
 * no other has come or gone. */
RuleRead *rule_memory_read(RuleMemory *memory, uint32_t at, const Space *space,
                           Atom *atom);
/* One is stored as ID, in SPACE. */
void rule_memory_copy(RuleRead *read, Space *space, AtomId id);
/* Whether the rule has yet to fire on what the match has chosen in its READS, and
 * on VALUES, what it has found out about all the atoms of a kind, its variables
 * numbered, or NULL. */
bool rule_memory_new(RuleMemory *memory, uint32_t reads, Atom *values);
/* Whether the match that has fired may fire again, for a rule equal to this. */
static inline bool rule_memory_repeats(const RuleMemory *memory) {
    return memory->reads && memory->reads[0].here > 1u;
}
/* The firing that was found new has happened, */
void rule_memory_keep(RuleMemory *memory);
/* or it has not. */
void rule_memory_drop(RuleMemory *memory);
void rule_memory_free(RuleMemory *memory);
void rule_memory_storage_census(const RuleMemory *memory, CettaStorageCensus *c);

/* COUNT copies of ID leave S (space_look_tell). */
void space_copies_left(Space *s, AtomId id, uint64_t count);
/* Departures in a committed copy, including those replaced with equal atoms. */
void space_copies_committed(Space *s, const SpaceEntry *changes, bool nested, bool replay);
/* The id for ATOM where S stores it without one, as the rows of a source are:
 * the same for all that are equal.  NONE where it has none yet, unless MAKE. */
AtomId space_copies_id(const Space *s, Atom *atom, bool make);
/* S ends. */
void space_copies_end(Space *s);
void space_copies_storage_census(const Space *s, CettaStorageCensus *c);

/* How many atoms some rule remembers; none leaves unnoticed. */
extern _Atomic uint64_t g_space_copies;

static inline bool space_copies_counted(void) {
    return atomic_load_explicit(&g_space_copies, memory_order_relaxed) != 0u;
}

#endif
