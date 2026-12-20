#include "src/space.h"

#include <assert.h>
#include <stdlib.h>

bool __real_space_head_snapshot_init(Space *, SpaceHeadSnapshot *);

static void replace_input(Space *space) {
    Space empty;
    space_init_with_universe(&empty, space->native.universe);
    empty.kind = space->kind;
    space_replace_contents(space, &empty);
    space_free(&empty);
    assert(!space_length64(space));
}

#if defined(CHANGE_DURING_CURSOR)
static Space *input;
static bool changed;

static void check_changed(void) {
    assert(changed);
}

bool __wrap_space_head_snapshot_init(Space *space, SpaceHeadSnapshot *snapshot) {
    if (!__real_space_head_snapshot_init(space, snapshot)) return false;
    input = space;
    if (atexit(check_changed)) abort();
    return true;
}

SpaceMatchProjectionStatus __real_space_match_projection_advance(
    SpaceMatchProjectionCursor *, uint64_t, SpaceMatchProjectionVisit, void *, uint64_t *);

SpaceMatchProjectionStatus __wrap_space_match_projection_advance(
    SpaceMatchProjectionCursor *cursor, uint64_t allowance,
    SpaceMatchProjectionVisit visit, void *owner, uint64_t *used) {
    SpaceMatchProjectionStatus status =
        __real_space_match_projection_advance(cursor, allowance, visit, owner, used);
    if (!changed && status == SPACE_MATCH_PROJECTION_PAUSED && used && *used) {
        replace_input(input);
        changed = true;
    }
    return status;
}
#else
/* A different client replaces the facts just after the capture. */
bool __wrap_space_head_snapshot_init(Space *space, SpaceHeadSnapshot *snapshot) {
    if (!__real_space_head_snapshot_init(space, snapshot)) return false;
    replace_input(space);
    assert(!space_read_token_matches_live_space(snapshot->cursor.read, space));
    return true;
}
#endif
