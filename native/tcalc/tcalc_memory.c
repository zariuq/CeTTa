#include "tcalc_memory.h"

#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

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

void tc_out_of_memory_status(int status) { atomic_store(&status_of_the_end, status); }

_Noreturn void tc_out_of_memory(void) {
    int status = atomic_load(&status_of_the_end);
    fflush(stdout);
    fputs("error: out of memory\n", stderr);
    if (status < 0) abort();
    exit(status);
}
