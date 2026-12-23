#ifndef CETTA_SPACE_LOOK_H
#define CETTA_SPACE_LOOK_H

#include "atom.h"
#include "shared_transition.h"
#include "term_universe.h"

#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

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
 * A look is one thread's.  What this thread writes tells its own looks
 * nothing: a step reads its own writes, as it does alone.  Where no other
 * branch can act no look is opened, and each function here is a test of one
 * thread-local pointer. */

struct Space;
struct SharedName;
struct SharedNames;
struct SpaceWatch;

typedef struct CettaLook {
    struct CettaLook *enclosing;  /* what this look answers is read there too */
    struct SpaceWatch *watches;   /* one for each space it asked, newest first */
    struct SpaceWatch **by_space; /* ... found by the space, once many */
    uint32_t spaces, slots;
    uint32_t covered;             /* the enclosing reader's cover, meanwhile */
    const void *thread;
    bool reads;
    _Atomic bool told;            /* something it read may have changed */
} CettaLook;

/* The calling thread's innermost look that reads now. */
extern _Thread_local CettaLook *cetta_look;
/* Nonzero while a reader runs that has said itself what it asks. */
extern _Thread_local uint32_t cetta_look_covered;

/* From here to space_look_rest what the thread reads belongs to LOOK, which
 * is all zero at first, and to the looks around it. */
void space_look_read(CettaLook *look);
void space_look_rest(CettaLook *look);
/* LOOK is all zero again, and is told nothing more.  Called holding nothing,
 * since a space may end with the last look at it. */
void space_look_end(CettaLook *look);

static inline bool space_look_told(const CettaLook *look) {
    return atomic_load_explicit(&look->told, memory_order_acquire);
}

/* The spaces LOOK has asked, one by one while VISIT answers true: a step
 * holds them all when it asks whether it was told anything. */
typedef bool (*SpaceLookVisit)(void *context, struct Space *space);
bool space_look_each_space(const CettaLook *look, SpaceLookVisit visit,
                           void *context);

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
/* Which space the name with the symbol ID stands for among NAMES, or any name
 * for SYMBOL_ID_NONE: names are read without a guard. */
void space_look_ask_name(const struct SharedNames *names, SymbolId id);

/* The calling thread copies S, which it holds, and will read the copy in its
 * place (Space.stands_for).  From here on the looks that read now know what
 * others change in S, and what is asked of the copy is asked of S as it was
 * when it was copied. */
void space_look_follow(const struct Space *s);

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

/* ── What a writer tells ────────────────────────────────────────────────────
 *
 * Told while the writer holds the space, before anyone can read the change. */

/* DELTA copies of the atom ID come to S or leave it; DELTA 0: some atoms
 * headed by the symbol ID do; ID CETTA_ATOM_ID_NONE: nobody can say which. */
void space_look_tell(struct Space *s, AtomId id, int64_t delta);
/* The definitions in S change. */
void space_look_tell_definitions(struct Space *s);
/* Whether somebody may be told of a change of S at all. */
bool space_look_watched(const struct Space *s);
/* S is gone: what was read there stays read. */
void space_look_forget(struct Space *s);
/* GIVEN is the latest of NAMES.  The caller keeps other givers away; nobody
 * finds the name so before every look that asked it is told. */
void space_look_name_given(struct SharedNames *names,
                           const struct SharedName *given);

#endif
