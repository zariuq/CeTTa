#ifndef CETTA_HOST_SERVICES_H
#define CETTA_HOST_SERVICES_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

typedef enum { CETTA_HOST_OK, CETTA_HOST_IO, CETTA_HOST_MEMORY, CETTA_HOST_INTERRUPTED } CettaHostFailure;
typedef struct {
    void *context;
    bool (*write)(void *, unsigned channel, const char *, size_t);
    bool (*flush)(void *, unsigned channel);
    bool (*poll)(void *);
    void (*foreign)(void *, bool entering);
    bool keeps_process;
} CettaHostServices;
typedef struct {
    void *context;
    void (*notify)(void *, bool);
} CettaHostForeignScope;
void cetta_host_foreign_enter(CettaHostForeignScope *);
void cetta_host_foreign_leave(CettaHostForeignScope *);
typedef struct CettaHostScope {
    struct CettaHostScope *previous;
    CettaHostServices services;
    unsigned until_poll;
    bool polling;
    CettaHostFailure failure;
} CettaHostScope;

/* ── The order of what is printed ───────────────────────────────────────────
 * Whatever has a place in this line is written before what takes one later.
 * A step takes its place while it still holds what it changed, so that whoever
 * reads the change prints after it. */
typedef struct CettaOutputPlace {
    struct CettaOutputPlace *before, *after;
    bool taken;
} CettaOutputPlace;

typedef struct {
    const char *text;
    size_t length;
    unsigned channel;
    uint32_t mark;              /* what CettaHeldOutput.piece gave it */
} CettaHeldPiece;

/* A step of the program that may turn out not to have happened keeps what it
 * prints until that is known (cetta_host_output_hold).  All zero at first. */
typedef struct CettaHeldOutput {
    struct CettaHeldOutput *around;
    char *bytes;                /* each piece, and its text after it */
    size_t length, capacity;
    CettaOutputPlace place;
    bool entered;
    /* Asked about each before it is kept, when not NULL: false where it is not
     * to be printed (again). */
    bool (*piece)(void *context, CettaHeldPiece *piece);
    void *context;
} CettaHeldOutput;

typedef struct {
    FILE *stream;
    char *bytes;
    size_t length, capacity;
    unsigned channel;
    int error;
    CettaHostScope *scope;
    CettaHeldOutput *held;
    CettaOutputPlace place;
} CettaHostOutput;

void cetta_host_scope_enter(CettaHostScope *, const CettaHostServices *);
/* The directory, the environment, the descriptors 0 to 2 and the signals belong to the
 * whole process. True if this one is another program's, which has not let us change them. */
bool cetta_host_keeps_process(void) __attribute__((weak));
void cetta_host_scope_leave(CettaHostScope *);
void cetta_host_fail(CettaHostFailure);
CettaHostFailure cetta_host_failure(void);
bool cetta_host_poll(void) __attribute__((weak));
bool cetta_host_has_poll(void) __attribute__((weak));
bool cetta_host_poll_immediate(void) __attribute__((weak));
bool cetta_host_output_open(CettaHostOutput *, unsigned) __attribute__((weak));
bool cetta_host_output_close(CettaHostOutput *) __attribute__((weak));
bool cetta_host_output_flush(unsigned) __attribute__((weak));
/* From _hold to _rest the calling thread's output is kept in HELD. */
void cetta_host_output_hold(CettaHeldOutput *held) __attribute__((weak));
void cetta_host_output_rest(CettaHeldOutput *held) __attribute__((weak));
/* Whether the calling thread's output is kept, or CHANNEL's text now has been. */
bool cetta_host_output_held(void) __attribute__((weak));
bool cetta_host_output_keep(unsigned channel, const char *text, size_t length)
    __attribute__((weak));
/* The piece at *AT in HELD, which is moved on; false: there is none. */
bool cetta_host_output_next(const CettaHeldOutput *held, size_t *at,
                            CettaHeldPiece *piece) __attribute__((weak));
/* What HELD has kept stands in line now, and _write writes it in its turn.
 * _drop: the step has not happened. */
void cetta_host_output_line_up(CettaHeldOutput *held) __attribute__((weak));
bool cetta_host_output_write(CettaHeldOutput *held) __attribute__((weak));
void cetta_host_output_drop(CettaHeldOutput *held) __attribute__((weak));

/* Standalone scalar tools retain ordinary stdio without a host owner. */
static inline bool cetta_output_open(CettaHostOutput *output, unsigned channel) {
    if (cetta_host_output_open) return cetta_host_output_open(output, channel);
    *output = (CettaHostOutput){.stream = channel ? stderr : stdout};
    return true;
}
static inline bool cetta_output_close(CettaHostOutput *output) {
    return cetta_host_output_close ? cetta_host_output_close(output) : fflush(output->stream) == 0;
}
static inline bool cetta_output_flush(unsigned channel) {
    return cetta_host_output_flush ? cetta_host_output_flush(channel) : fflush(channel ? stderr : stdout) == 0;
}
#endif
