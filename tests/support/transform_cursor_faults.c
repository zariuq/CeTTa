#include "space.h"

#include <stdio.h>
#include <stdlib.h>

/* Linked only into the stream-control fault executable.  One scan of a space,
 * opened or resumed from a copy, is refused: the one the environment names,
 * counted from 1 over the run.  The check names each in turn until a run
 * needs fewer, so it finds the scans that come after an accepted effect
 * however the search is arranged. */
static bool scan_refused(void) {
    static size_t scans;
    const char *setting = getenv("CETTA_TEST_SPACE_SCAN_REFUSE_AT");
    size_t refuse_at = setting ? (size_t)strtoull(setting, NULL, 10) : 0u;
    if (++scans != refuse_at)
        return false;
    fprintf(stderr, "space-scan-test-refusal %zu\n", scans);
    return true;
}

bool __real_space_occurrence_cursor_init(
    Space *space, Atom *pattern, SpaceOccurrenceCursor *cursor);

bool __wrap_space_occurrence_cursor_init(
    Space *space, Atom *pattern, SpaceOccurrenceCursor *cursor) {
    return !scan_refused() &&
        __real_space_occurrence_cursor_init(space, pattern, cursor);
}

bool __real_space_occurrence_cursor_clone(
    const SpaceOccurrenceCursor *source, SpaceOccurrenceCursor *dest);

bool __wrap_space_occurrence_cursor_clone(
    const SpaceOccurrenceCursor *source, SpaceOccurrenceCursor *dest) {
    return !scan_refused() &&
        __real_space_occurrence_cursor_clone(source, dest);
}
