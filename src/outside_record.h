#ifndef CETTA_OUTSIDE_RECORD_H
#define CETTA_OUTSIDE_RECORD_H

#include "atom.h"
#include "call_outcome.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* What a step has asked of the world outside the program.
 *
 * A step that is told that something it read has changed counts for nothing
 * and runs again (space_look.h).  Nobody has seen what it did to spaces, names
 * and states; but a file it wrote is written, and a process it ran has run.
 * So a step keeps every such call with its reply, and when its next try comes
 * to the same call it is given the reply: the world is asked once.
 *
 * What a try has only looked at outside is kept too, since what it asks
 * afterwards may depend on it.  Looks after the last call that acted are
 * forgotten with the try, and the next one looks again.
 *
 * A try that comes to another call while calls that acted are left has gone
 * another way than the world has seen.  No history of the program explains
 * that, so the step ends with an error which names those calls.
 *
 * A transform's questions may be asked in another order the next time, and
 * those whose candidates have gone are not asked again.  So each question has
 * a list of its own; question 0 is the step's own code. */

typedef enum {
    CETTA_OUTSIDE_FREE = 0, /* its reply follows from its arguments, or all it
                             * does is done by code of the program it runs */
    CETTA_OUTSIDE_KEPT,     /* the step keeps to itself what it does */
    CETTA_OUTSIDE_LOOKS,    /* it changes nothing, and may answer otherwise the
                             * next time */
    CETTA_OUTSIDE_OWN,      /* it changes at most what its handles stand for */
    CETTA_OUTSIDE_WAITS,    /* it acts, but has done nothing when interrupted */
    CETTA_OUTSIDE_ACTS,
} CettaOutsideKind;

/* What the operation of that name does, whose first argument is the word TOLD
 * (or NULL); ACTS where nothing else is known.  *ALONE: the name says it. */
CettaOutsideKind cetta_outside_kind(const char *name, const char *told,
                                    bool *alone);

typedef struct {
    Atom *call;             /* NULL: TEXT was printed to CHANNEL */
    bool relation;          /* CALL ends in what else a relation was told */
    CettaCallOutcome reply;
    const char *text;
    size_t length;
    uint32_t question;
    uint8_t channel;
    bool acts;
    bool moves;             /* it changed what a handle of the step stands for */
    bool spent;             /* its reply cannot be given a second time */
} CettaOutsideEntry;

typedef struct {
    Atom *question;         /* NULL: the step's own code */
    size_t next;            /* its next call is looked for from here on */
    bool asked;             /* by this try */
} CettaOutsideQuestion;

/* What a transaction keeps from others until it is over.  A step that begins again after it
 * has acted keeps it on: replies that rest on it are given again. */
typedef void CettaOutsideLetGo(void *context, uint64_t subject);
typedef struct {
    CettaOutsideLetGo *let_go;
    void *context;
    uint64_t subject;
} CettaOutsideKept;

/* All zero at first. */
typedef struct {
    uint64_t step;          /* the number that its tries share */
    CettaOutsideKept *holds;
    size_t hold_len, hold_capacity;
    Arena arena;
    bool open;
    CettaOutsideEntry *entries;
    size_t len, capacity;
    size_t given;           /* those before it are of tries that were lost */
    CettaOutsideQuestion *questions;
    size_t question_len, question_capacity;
    size_t question_unasked, question_next;
    /* How it was after the last entry that acts. */
    size_t acted_len, acted_questions;
    ArenaMark acted;
} CettaOutsideRecord;

typedef enum {
    CETTA_OUTSIDE_NEW,      /* no lost try made this call here */
    CETTA_OUTSIDE_GIVEN,
    CETTA_OUTSIDE_PARTED,   /* a lost try did something else here */
} CettaOutsideAnswer;

/* The list of QUESTION, asked by this try for the first time or once more. */
size_t cetta_outside_record_question(CettaOutsideRecord *record, Atom *question);

/* CALL in that list, whose reply is *ENTRY's when it is GIVEN.  What a lost try
 * only looked at before it may be missing now.  PARTS: a call that the lost
 * try did not make before it did *ENTRY has gone another way. */
CettaOutsideAnswer cetta_outside_record_ask(CettaOutsideRecord *record,
    size_t question, Atom *call, bool parts, const CettaOutsideEntry **entry);
CettaOutsideAnswer cetta_outside_record_ask_print(CettaOutsideRecord *record,
    size_t question, unsigned channel, const char *text, size_t length,
    const CettaOutsideEntry **entry);

/* This try has made the call, or shown the print, of ENTRY, which is copied. */
void cetta_outside_record_keep(CettaOutsideRecord *record,
                               const CettaOutsideEntry *entry);

/* LET_GO is called for SUBJECT when the record ends. */
void cetta_outside_record_hold(CettaOutsideRecord *record, CettaOutsideLetGo *let_go,
                               void *context, uint64_t subject);
/* What FROM keeps from others is kept by TO from now on. */
void cetta_outside_record_take_holds(CettaOutsideRecord *to, CettaOutsideRecord *from);

static inline bool cetta_outside_record_acted(const CettaOutsideRecord *record) {
    return record->acted_len != 0u;
}
/* Whether this try, after its last call that acted, made a call whose reply
 * names ID: (NAME ID); or, for EVER, it or one before it did at any time. */
bool cetta_outside_record_made(const CettaOutsideRecord *record, const Atom *id,
                               bool ever);

/* The try is lost, and another one begins. */
void cetta_outside_record_again(CettaOutsideRecord *record);
/* What the lost step of FROM did belongs to the step of TO from now on, as if
 * a lost try of its own had done it, and so does what it keeps from others. */
void cetta_outside_record_absorb(CettaOutsideRecord *to, CettaOutsideRecord *from);

/* The next entry from *AT on that acted in a lost try and that this one has not
 * come to; NULL: there is none.  SEARCH: a question that this try has not asked
 * may leave what it did. */
const CettaOutsideEntry *cetta_outside_record_left(
    const CettaOutsideRecord *record, bool search, size_t *at);

void cetta_outside_record_end(CettaOutsideRecord *record);

#endif
