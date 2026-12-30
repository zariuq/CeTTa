#ifndef CETTA_NATIVE_MEMORY_H
#define CETTA_NATIVE_MEMORY_H
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

typedef struct CettaNativeMemory CettaNativeMemory;
typedef struct { CettaNativeMemory *previous; bool selected; } CettaNativeMemoryScope;
CettaNativeMemory *cetta_native_memory_new(uint64_t limit);
void cetta_native_memory_retain(CettaNativeMemory *);
void cetta_native_memory_release(CettaNativeMemory *);
void cetta_native_memory_enter(CettaNativeMemoryScope *, CettaNativeMemory *) __attribute__((weak));
void cetta_native_memory_leave(CettaNativeMemoryScope *) __attribute__((weak));
CettaNativeMemory *cetta_native_memory_current(void) __attribute__((weak));
bool cetta_native_memory_recover(void) __attribute__((weak));
bool cetta_native_memory_failed(void) __attribute__((weak));
void cetta_native_memory_abandon(void) __attribute__((weak));
bool cetta_native_memory_abandoned(const CettaNativeMemory *) __attribute__((weak));
bool cetta_native_memory_limited(void) __attribute__((weak));
/* The block's owner may differ from the current allocation scope. Only
 * uncharged blocks can be parked in a thread cache shared by engines. */
bool cetta_native_memory_charged(const void *block) __attribute__((weak));
/* The allocator is optional in standalone components. A finite owner lives
 * as long as any of its blocks, including blocks carried to another thread.
 * A zero count therefore skips both scope and block lookups in pool paths. */
extern _Atomic size_t cetta_native_limited_owners __attribute__((weak));
static inline bool cetta_native_memory_has_limits(void) {
    return &cetta_native_limited_owners &&
        atomic_load_explicit(&cetta_native_limited_owners, memory_order_relaxed) != 0u;
}
static inline bool cetta_native_memory_can_reuse(void) {
    return !cetta_native_memory_has_limits() || !cetta_native_memory_limited();
}
static inline bool cetta_native_memory_can_cache(const void *block) {
    return !cetta_native_memory_has_limits() || !cetta_native_memory_charged(block);
}
uint64_t cetta_native_memory_used(const CettaNativeMemory *);
void cetta_native_memory_clear_failure(CettaNativeMemory *);
void *cetta_native_malloc(size_t) __attribute__((weak));
void *cetta_native_calloc(size_t, size_t) __attribute__((weak));
void *cetta_native_realloc(void *, size_t) __attribute__((weak));
void cetta_native_free(void *) __attribute__((weak));
char *cetta_native_strdup(const char *) __attribute__((weak));
char *cetta_native_strndup(const char *, size_t) __attribute__((weak));
#endif
