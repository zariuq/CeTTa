#define _GNU_SOURCE
#include "host_services.h"
#include "native_memory.h"
#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static _Thread_local CettaHostScope *current;

/* A question that prints does something (eval.h). */
bool eval_may_act(void) __attribute__((weak));

void cetta_host_foreign_enter(CettaHostForeignScope *scope) {
    *scope = (CettaHostForeignScope){0};
    if (current && current->services.foreign) {
        scope->context = current->services.context;
        scope->notify = current->services.foreign;
        scope->notify(scope->context, true);
    }
}
void cetta_host_foreign_leave(CettaHostForeignScope *scope) {
    if (scope->notify) {
        scope->notify(scope->context, false);
        scope->notify = NULL;
    }
}

void cetta_host_scope_enter(CettaHostScope *scope, const CettaHostServices *services) {
    *scope = (CettaHostScope){.previous = current, .services = services ? *services : (CettaHostServices){0}};
    current = scope;
}
void cetta_host_scope_leave(CettaHostScope *scope) { current = scope->previous; }
bool cetta_host_keeps_process(void) {
    const CettaHostScope *scope = current;
    while (scope && !scope->services.keeps_process) scope = scope->previous;
    return scope;
}
void cetta_host_fail(CettaHostFailure failure) {
    if (current && current->failure == CETTA_HOST_OK) current->failure = failure;
}
CettaHostFailure cetta_host_failure(void) { return current ? current->failure : CETTA_HOST_OK; }
bool cetta_host_has_poll(void) { return current && current->services.poll; }
bool cetta_host_poll_immediate(void) {
    if (!current) return false;
    if (current->failure != CETTA_HOST_OK) return true;
    if (!current->services.poll || current->polling) return false;
    current->polling = true;
    bool stop = current->services.poll(current->services.context);
    current->polling = false;
    if (stop) cetta_host_fail(CETTA_HOST_INTERRUPTED);
    return stop;
}
bool cetta_host_poll(void) {
    if (!current) return false;
    if (current->failure != CETTA_HOST_OK) return true;
    if (current->until_poll) { current->until_poll--; return false; }
    current->until_poll = 1023u;
    return cetta_host_poll_immediate();
}
/* ── The line of what is to be written ── */

static pthread_mutex_t line_mutex = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t line_moved = PTHREAD_COND_INITIALIZER;
static CettaOutputPlace *line_first, *line_last;
static _Atomic size_t line_length;

static void line_take(CettaOutputPlace *place) {
    pthread_mutex_lock(&line_mutex);
    *place = (CettaOutputPlace){.before = line_last, .taken = true};
    *(line_last ? &line_last->after : &line_first) = place;
    line_last = place;
    atomic_fetch_add_explicit(&line_length, 1u, memory_order_release);
    pthread_mutex_unlock(&line_mutex);
}

static void line_wait(const CettaOutputPlace *place) {
    if (!place->taken) return;
    pthread_mutex_lock(&line_mutex);
    while (line_first != place) pthread_cond_wait(&line_moved, &line_mutex);
    pthread_mutex_unlock(&line_mutex);
}

static void line_leave(CettaOutputPlace *place) {
    if (!place->taken) return;
    pthread_mutex_lock(&line_mutex);
    *(place->before ? &place->before->after : &line_first) = place->after;
    *(place->after ? &place->after->before : &line_last) = place->before;
    atomic_fetch_sub_explicit(&line_length, 1u, memory_order_release);
    pthread_cond_broadcast(&line_moved);
    pthread_mutex_unlock(&line_mutex);
    *place = (CettaOutputPlace){0};
}

/* ── What a step keeps ── */

static _Thread_local CettaHeldOutput *held_output;

void cetta_host_output_hold(CettaHeldOutput *held) {
    held->around = held_output;
    held->entered = true;
    held_output = held;
}

void cetta_host_output_rest(CettaHeldOutput *held) {
    if (!held->entered) return;
    held_output = held->around;
    held->around = NULL;
    held->entered = false;
}

bool cetta_host_output_held(void) { return held_output != NULL; }

static bool held_append(CettaHeldOutput *held, const void *bytes, size_t length) {
    if (length > SIZE_MAX - held->length) return false;
    size_t needed = held->length + length;
    if (needed > held->capacity) {
        size_t capacity = held->capacity ? held->capacity : 128u;
        while (capacity < needed && capacity <= SIZE_MAX / 2u) capacity *= 2u;
        if (capacity < needed) capacity = needed;
        char *next = realloc(held->bytes, capacity);
        if (!next) return false;
        held->bytes = next;
        held->capacity = capacity;
    }
    if (length) memcpy(held->bytes + held->length, bytes, length);
    held->length = needed;
    return true;
}

bool cetta_host_output_keep(unsigned channel, const char *text, size_t length) {
    CettaHeldOutput *held = held_output;
    if (!held) return false;
    CettaHeldPiece piece = {.text = text, .length = length, .channel = channel != 0u};
    if (held->piece && !held->piece(held->context, &piece)) return true;
    size_t before = held->length;
    if (held_append(held, &piece, sizeof(piece)) && held_append(held, text, length))
        return true;
    held->length = before;
    cetta_host_fail(CETTA_HOST_MEMORY);
    return false;
}

bool cetta_host_output_next(const CettaHeldOutput *held, size_t *at,
                            CettaHeldPiece *piece) {
    if (*at >= held->length) return false;
    memcpy(piece, held->bytes + *at, sizeof(*piece));
    piece->text = held->bytes + *at + sizeof(*piece);
    *at += sizeof(*piece) + piece->length;
    return true;
}

void cetta_host_output_line_up(CettaHeldOutput *held) {
    if (held->length && !held->place.taken) line_take(&held->place);
}

void cetta_host_output_drop(CettaHeldOutput *held) {
    line_leave(&held->place);
    free(held->bytes);
    held->bytes = NULL;
    held->length = held->capacity = 0u;
}

bool cetta_host_output_write(CettaHeldOutput *held) {
    if (!held->length) return true;
    cetta_host_output_line_up(held);
    line_wait(&held->place);
    bool ok = true, to[2] = {false, false};
    bool service = current && current->services.write;
    if (!service) { flockfile(stdout); flockfile(stderr); }
    unsigned last = 0u;
    CettaHeldPiece piece;
    for (size_t at = 0u; cetta_host_output_next(held, &at, &piece); last = piece.channel) {
        /* What goes to the two streams in turn arrives in turn. */
        if (!service && to[last] && piece.channel != last)
            ok = fflush(last ? stderr : stdout) == 0 && ok;
        ok = (service
            ? current->services.write(current->services.context, piece.channel,
                                      piece.text, piece.length)
            : fwrite(piece.text, 1u, piece.length, piece.channel ? stderr : stdout) ==
                  piece.length) && ok;
        to[piece.channel] = true;
    }
    for (unsigned channel = 0u; channel < 2u; channel++)
        if (to[channel])
            ok = (!service ? fflush(channel ? stderr : stdout) == 0
                  : !current->services.flush ||
                    current->services.flush(current->services.context, channel)) && ok;
    if (!service) { funlockfile(stderr); funlockfile(stdout); }
    cetta_host_output_drop(held);
    if (!ok) cetta_host_fail(CETTA_HOST_IO);
    return ok;
}

static ssize_t capture(void *pointer, const char *bytes, size_t length) {
    CettaHostOutput *output = pointer;
    if (output->error || length > SIZE_MAX - output->length) {
        output->error = ENOMEM; errno = ENOMEM; return -1;
    }
    size_t needed = output->length + length;
    if (needed > output->capacity) {
        size_t capacity = output->capacity ? output->capacity : 128u;
        while (capacity < needed && capacity <= SIZE_MAX / 2u) capacity *= 2u;
        if (capacity < needed) capacity = needed;
        char *next = realloc(output->bytes, capacity);
        if (!next) { output->error = ENOMEM; return -1; }
        output->bytes = next; output->capacity = capacity;
    }
    if (length) memcpy(output->bytes + output->length, bytes, length);
    output->length += length;
    return (ssize_t)length;
}
/* What is written between open and close stands together in the stream,
 * whatever other threads write. */
bool cetta_host_output_open(CettaHostOutput *output, unsigned channel) {
    *output = (CettaHostOutput){.stream = channel ? stderr : stdout, .channel = channel};
    if (eval_may_act && !eval_may_act())
        return false;
    output->held = held_output;
    if (!output->held && atomic_load_explicit(&line_length, memory_order_acquire)) {
        line_take(&output->place);
        line_wait(&output->place);
    }
    if (!output->held && (!current || !current->services.write)) {
        flockfile(output->stream);
        return true;
    }
    output->scope = output->held ? NULL : current;
    output->stream = fopencookie(output, "w", (cookie_io_functions_t){.write = capture});
    if (!output->stream) {
        line_leave(&output->place);
        cetta_host_fail(CETTA_HOST_MEMORY);
        return false;
    }
    setvbuf(output->stream, NULL, _IONBF, 0u);
    return true;
}
bool cetta_host_output_close(CettaHostOutput *output) {
    if (!output->scope && !output->held) {
        bool flushed = fflush(output->stream) == 0;
        funlockfile(output->stream);
        line_leave(&output->place);
        return flushed;
    }
    bool ok = !ferror(output->stream);
    if (fclose(output->stream)) ok = false;
    if (output->error) { cetta_host_fail(CETTA_HOST_MEMORY); ok = false; }
    if (output->held) {
        ok = ok && cetta_host_output_keep(output->channel, output->bytes, output->length);
        free(output->bytes);
        return ok;
    }
    if (ok && output->length)
        ok = output->scope->services.write(output->scope->services.context,
            output->channel, output->bytes, output->length);
    if (ok && output->scope->services.flush)
        ok = output->scope->services.flush(output->scope->services.context, output->channel);
    line_leave(&output->place);
    free(output->bytes);
    if (!ok) cetta_host_fail(CETTA_HOST_IO);
    return ok;
}
bool cetta_host_output_flush(unsigned channel) {
    if (held_output) return true;
    if (!current || !current->services.write) return fflush(channel ? stderr : stdout) == 0;
    bool ok = !current->services.flush || current->services.flush(current->services.context, channel);
    if (!ok) cetta_host_fail(CETTA_HOST_IO);
    return ok;
}
