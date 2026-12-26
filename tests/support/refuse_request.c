/* A library to load before a program. It refuses the request for memory whose number stands in REFUSED_REQUEST. If
 * REQUESTS_FILE names a file, the number of all requests is written into it at the end. It hands the others on to the
 * functions of glibc. */
#define _GNU_SOURCE
#include <errno.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/prctl.h>

extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);

static atomic_ulong requests;
static unsigned long refused;

__attribute__((constructor)) static void read_number(void) {
    const char *number = getenv("REFUSED_REQUEST");
    refused = number ? strtoul(number, NULL, 10) : 0;
    /* Many runs are meant to end by abort(): none of them is a crash to be reported by the system. */
    prctl(PR_SET_DUMPABLE, 0);
}

__attribute__((destructor)) static void write_number(void) {
    unsigned long made = atomic_load(&requests);
    const char *name = getenv("REQUESTS_FILE");
    FILE *file = name ? fopen(name, "w") : NULL;
    if (file) {
        fprintf(file, "%lu\n", made);
        fclose(file);
    }
}

static int refuse(void) {
    if (atomic_fetch_add(&requests, 1) + 1 != refused) return 0;
    errno = ENOMEM;
    return 1;
}

void *malloc(size_t size) { return refuse() ? NULL : __libc_malloc(size); }
void *calloc(size_t count, size_t size) { return refuse() ? NULL : __libc_calloc(count, size); }
void *realloc(void *old, size_t size) { return refuse() ? NULL : __libc_realloc(old, size); }
