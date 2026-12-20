/* Shifts a measured program's heap by CETTA_LAYOUT_HEAP_OFFSET bytes before
 * the program runs, by allocating and keeping that much once.  Which byte of
 * a page each later allocation starts at decides how often hot loads split
 * across pages; it is fixed for a given binary and input, so sampling it is
 * part of sampling layouts.  The ordinary-performance comparison gives the
 * baseline and the candidate of each matched pair the same offset. */
#include <stdlib.h>

__attribute__((constructor)) static void cetta_layout_heap_offset(void) {
    const char *setting = getenv("CETTA_LAYOUT_HEAP_OFFSET");
    if (!setting || !*setting)
        return;
    char *end = NULL;
    unsigned long bytes = strtoul(setting, &end, 10);
    if (end == setting || *end || bytes == 0 || bytes > 65536)
        return;
    volatile char *held = malloc(bytes);
    if (held)
        held[0] = 0;
}
