#ifndef PL_SOURCES_H
#define PL_SOURCES_H
#include "activation.h"
#include <sys/types.h>
#include <time.h>

/* That a text was to be loaded into the module INTO. It was asked for by a
 * directive or a goal on a line of TEXT, or, without a text, by the user. */
typedef struct {
    Name into, text;
    unsigned line;
    Atom *options;
} PlContext;
typedef struct {
    Name text;
    struct timespec changed;
    unsigned line; /* of the directive */
} PlInclusion;
/* A text that was read. A file is the same one by whatever name it is reached.
 * What a program reads from a stream of its own is known by the name that it
 * gives. */
typedef struct PlSource {
    struct PlSource *next; /* the one that came before it */
    Name origin;
    dev_t device;
    ino_t inode;
    struct timespec changed; /* the file when it was read last, 0 for a stream */
    struct timespec loaded;  /* when its last load began */
    Name module;             /* that the text defines */
    Name into; /* the module that has the clauses, where the text names none */
    unsigned loads;  /* none if it was only included */
    bool partial;    /* its load ended with an error, or nothing is left of it */
    bool unloaded, loading;
    PlContext *contexts;
    PlInclusion *inclusions;
    size_t context_count, context_room, inclusion_count, inclusion_room;
    Name derived; /* the file that the text was made from */
    struct timespec derived_changed;
} PlSource;
/* A goal that initialization/1,2 names. */
typedef struct PlInit {
    Term *goal;
    struct PlInit *next;  /* that waits for the same text to end */
    struct PlInit *later; /* of those of all texts */
    Name when, module, text, unit;
    unsigned line;
} PlInit;

PlSource *pl_new_source(Pl *);
PlSource *pl_source_named(const Pl *, Name origin);
PlSource *pl_source_of(const Pl *, FILE *);
bool pl_source_changed(const PlSource *, FILE *);
void pl_source_begins(Pl *, PlSource *, FILE *, Name origin, bool included);
void pl_source_includes(Pl *, PlSource *, const PlSource *part, unsigned line);
void pl_loaded_into(Pl *, PlSource *, Name into, Name text, unsigned line, Term *options);
PlInit *pl_new_init(Pl *, Name module, Term *goal, Name when);
#endif
