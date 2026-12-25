#ifdef __linux__
#ifndef _GNU_SOURCE
#define _GNU_SOURCE   /* fopencookie */
#endif
#elif !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L   /* open_memstream */
#endif
#include "tcalc_memory.h"

#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The memory of a process is one, so its reserve is one for all searches. Untouched, it only takes addresses. */
static _Atomic(void *) reserve;
static atomic_bool is_short;
static atomic_int status_of_the_end = -1;

/* From a size that holds the arrays of a long step to one that holds those of a short one. */
static const size_t RESERVES[] = {(size_t)64 << 20, (size_t)8 << 20, (size_t)1 << 20};
/* What an array gets where memory is short: enough for the rest of a step. */
enum { SMALL_STEP = 1 << 16 };

bool tc_memory_reserve(void) {
    if (atomic_load(&reserve)) return true;
    void *held = NULL;
    for (size_t i = 0; !held && i < sizeof RESERVES / sizeof *RESERVES; ++i) held = malloc(RESERVES[i]);
    if (held) {
        void *none = NULL;
        if (!atomic_compare_exchange_strong(&reserve, &none, held)) free(held);
    }
    atomic_store(&is_short, !held);
    return held != NULL;
}

bool tc_memory_short(void) { return atomic_load_explicit(&is_short, memory_order_relaxed); }

bool tc_memory_refused(void) {
    void *held = atomic_exchange(&reserve, NULL);
    if (held) atomic_store(&is_short, true);
    free(held);
    return tc_memory_short();
}

void *tc_memory_bytes(void *old, size_t bytes) {
    void *made = realloc(old, bytes);
    return made || !tc_memory_refused() ? made : realloc(old, bytes);
}

void *tc_memory(void *old, size_t count, size_t size) {
    return count > SIZE_MAX / size ? NULL : tc_memory_bytes(old, count ? count * size : 1);
}

void *tc_memory_zero(size_t count, size_t size) {
    void *made = calloc(count ? count : 1, size);
    return made || !tc_memory_refused() ? made : calloc(count ? count : 1, size);
}

void *tc_memory_more(void *array, size_t *capacity, size_t size) {
    size_t held = *capacity, most = SIZE_MAX / size;
    size_t more[] = {held ? held : 16, held / 8 + 16, SMALL_STEP / size + 1};
    enum { STEPS = sizeof more / sizeof *more };
    for (size_t i = tc_memory_short() ? STEPS - 1 : 0; i < STEPS; ++i) {
        if (more[i] > most - held) continue;
        if (i == STEPS - 1 && !tc_memory_refused()) return NULL;
        void *made = realloc(array, (held + more[i]) * size);
        if (!made) continue;
        *capacity = held + more[i];
        return made;
    }
    return NULL;
}

void *tc_memory_beside(TcOldPlaces *old, void *array, size_t used, size_t *capacity, size_t size) {
    size_t held = *capacity, twice = held ? 2 * held : 16;
    if (old->count == sizeof old->place / sizeof *old->place || held > SIZE_MAX / 2) return NULL;
    void *made = tc_memory(NULL, twice, size);
    if (!made) return NULL;
    if (used) memcpy(made, array, used * size);
    old->place[old->count++] = array;
    *capacity = twice;
    return made;
}

void tc_memory_forget(TcOldPlaces *old) {
    while (old->count) free(old->place[--old->count]);
}

#ifdef __linux__
/* open_memstream of the GNU C library drops what finds no room, and neither ferror() nor fclose() tells. This stream
 * keeps no text from there on, and says so. */
typedef struct {
    char **text;
    size_t *length, capacity;
} Text;
/* The answers of most operations fit in here, so that these need no memory after the operation. */
enum { FIRST_TEXT = 1 << 13 };

static ssize_t text_write(void *cookie, const char *part, size_t length) {
    Text *t = cookie;
    size_t used = *t->length;
    while (*t->text && length >= t->capacity - used) {
        char *grown = tc_memory_more(*t->text, &t->capacity, 1);
        if (!grown) {
            free(*t->text);
            *t->length = 0;
        }
        *t->text = grown;
    }
    if (!*t->text) return 0;
    memcpy(*t->text + used, part, length);
    (*t->text)[*t->length = used + length] = 0;
    return (ssize_t)length;
}

static int text_end(void *cookie) {
    Text *t = cookie;
    bool whole = *t->text != NULL;
    char *fitted = whole ? realloc(*t->text, *t->length + 1) : NULL;
    if (fitted) *t->text = fitted;
    free(t);
    return whole ? 0 : EOF;
}

FILE *tc_text_open(char **text, size_t *length) {
    Text *t = tc_memory(NULL, 1, sizeof *t);
    *text = t ? tc_memory_bytes(NULL, FIRST_TEXT) : NULL;
    *length = 0;
    FILE *file = *text ? fopencookie(t, "w", (cookie_io_functions_t){.write = text_write, .close = text_end}) : NULL;
    if (file) {
        *t = (Text){text, length, FIRST_TEXT};
        **text = 0;
        return file;
    }
    free(*text);
    free(t);
    *text = NULL;
    return NULL;
}
#else
FILE *tc_text_open(char **text, size_t *length) { return open_memstream(text, length); }
#endif

bool tc_text_close(FILE *text) {
    bool whole = !ferror(text);
    return !fclose(text) && whole;
}

void tc_out_of_memory_status(int status) { atomic_store(&status_of_the_end, status); }

static _Noreturn void end_process(void) {
    int status = atomic_load(&status_of_the_end);
    if (status < 0) abort();
    exit(status);
}

_Noreturn void tc_out_of_memory(void) {
    fflush(stdout);
    fputs("error: out of memory\n", stderr);
    end_process();
}

_Noreturn void tc_internal_fault(const char *what) {
    fflush(stdout);
    fprintf(stderr, "error: fault in the search: %s\n", what);
    end_process();
}
