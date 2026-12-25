/* The requests for memory of a whole program pass here, its own ones and those that the C library makes for it, as for the
 * text of a stream. A sanitizer has functions of its own for them, and then they are the program's own ones only, for which
 * it is linked with --wrap=malloc, --wrap=calloc and --wrap=realloc. refuse() says which request gets nothing. */
#ifndef CETTA_TCALC_REFUSED_REQUESTS_H
#define CETTA_TCALC_REFUSED_REQUESTS_H

#include <errno.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>

static bool refuse(size_t bytes);

static bool refused(size_t count, size_t bytes) {
    if (!refuse(count && bytes > (size_t)-1 / count ? (size_t)-1 : count * bytes)) return false;
    errno = ENOMEM;
    return true;
}

#if defined(__GLIBC__) && !defined(__SANITIZE_ADDRESS__)
void *__libc_malloc(size_t);
void *__libc_calloc(size_t, size_t);
void *__libc_realloc(void *, size_t);
void *malloc(size_t bytes) { return refused(1, bytes) ? NULL : __libc_malloc(bytes); }
void *calloc(size_t count, size_t bytes) { return refused(count, bytes) ? NULL : __libc_calloc(count, bytes); }
void *realloc(void *old, size_t bytes) { return refused(1, bytes) ? NULL : __libc_realloc(old, bytes); }
void *__wrap_malloc(size_t bytes) { return malloc(bytes); }
void *__wrap_calloc(size_t count, size_t bytes) { return calloc(count, bytes); }
void *__wrap_realloc(void *old, size_t bytes) { return realloc(old, bytes); }
#else
void *__real_malloc(size_t);
void *__real_calloc(size_t, size_t);
void *__real_realloc(void *, size_t);
void *__wrap_malloc(size_t bytes) { return refused(1, bytes) ? NULL : __real_malloc(bytes); }
void *__wrap_calloc(size_t count, size_t bytes) { return refused(count, bytes) ? NULL : __real_calloc(count, bytes); }
void *__wrap_realloc(void *old, size_t bytes) { return refused(1, bytes) ? NULL : __real_realloc(old, bytes); }
#endif

#endif
