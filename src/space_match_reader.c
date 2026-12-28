#include "space_match_reader.h"
#include "native_memory.h"
#include <assert.h>

/* A closed structural read can postpone creating environments for the
 * rest of the scan. The caller retains the pattern and the arena. Only
 * the cursor owns the seed and the current unpublished binding. */
SpaceMatchCursorStatus space_match_stream_open(SpaceMatchStream *stream,
        Space *space, Arena *arena, Atom *resolved, const Bindings *seed,
        SpaceMatchScanOrder order) {
    *stream = (SpaceMatchStream){0};
    SpaceMatchCursorStatus status =
        space_match_scan_open(&stream->scan, space, arena, resolved, order, NULL);
    if (status != SPACE_MATCH_CURSOR_READY) return status;
    bindings_init(&stream->selected);
    if (!bindings_clone(&stream->seed, seed)) {
        space_match_scan_release(&stream->scan);
        return SPACE_MATCH_CURSOR_FAILED;
    }
    stream->reader = (MatchScanReader){
        .pattern = resolved, .seed = &stream->seed, .arena = arena
    };
    return SPACE_MATCH_CURSOR_READY;
}

SpaceMatchCursorStatus space_match_stream_open_join(SpaceMatchStream *stream,
        Space *space, Atom *const *patterns, size_t count, const Bindings *seed,
        SpaceMatchScanOrder order) {
    *stream = (SpaceMatchStream){0};
    stream->join = space_match_join_open(space, patterns, count,
                                         order == SPACE_MATCH_SCAN_NEWEST_FIRST);
    if (!stream->join)
        return cetta_native_memory_failed && cetta_native_memory_failed()
            ? SPACE_MATCH_CURSOR_FAILED : SPACE_MATCH_CURSOR_DECLINED;
    bindings_init(&stream->selected);
    if (!bindings_clone(&stream->seed, seed)) {
        space_match_join_free(stream->join);
        return SPACE_MATCH_CURSOR_FAILED;
    }
    return SPACE_MATCH_CURSOR_READY;
}

SpaceMatchScanStep space_match_join_next(SpaceMatchJoin *join, const Bindings *seed, Bindings *out) {
    SpaceMatchProjectionStatus status = space_match_join_advance(join, UINT64_MAX, NULL);
    if (status == SPACE_MATCH_PROJECTION_DONE) return SPACE_MATCH_SCAN_END;
    if (status != SPACE_MATCH_PROJECTION_ROW || !space_match_join_bind(join, seed, out))
        return SPACE_MATCH_SCAN_FAILED;
    space_match_join_take(join);
    return SPACE_MATCH_SCAN_OCCURRENCE;
}

SpaceMatchScanStep space_match_stream_peek(SpaceMatchStream *stream) {
    if (stream->ready) return SPACE_MATCH_SCAN_OCCURRENCE;
    if (stream->counted && !stream->remaining) return SPACE_MATCH_SCAN_END;
    SpaceMatchScanStep step = stream->join
        ? space_match_join_next(stream->join, &stream->seed, &stream->selected)
        : match_scan_next(&stream->scan, &stream->reader, &stream->selected);
    if (step == SPACE_MATCH_SCAN_OCCURRENCE) stream->ready = true;
    return step;
}

void space_match_stream_take(SpaceMatchStream *stream, Bindings *out) {
    assert(stream->ready && (!stream->counted || stream->remaining));
    bindings_move(out, &stream->selected);
    if (stream->counted) --stream->remaining;
    stream->ready = false;
}

void space_match_stream_release(SpaceMatchStream *stream) {
    bindings_free(&stream->selected);
    bindings_free(&stream->seed);
    if (stream->join) space_match_join_free(stream->join);
    else space_match_scan_release(&stream->scan);
}

/* A pure count has no consumer for the bindings. The shape decision for
 * consecutive copies of a closed record can then be shared. The copies
 * remain distinct both in the count and in a visit of the full answers. */
typedef struct {
    MatchScanReader reader;
    AtomId last;
    SpaceMatchOccurrenceVerdict verdict;
    SpaceMatchVisit visit;
    void *context;
} ReadPreview;

static SpaceMatchOccurrenceVerdict preview_record(void *context, const SpaceMatchScan *scan,
                                                  SpaceMatchScanOccurrence occurrence) {
    ReadPreview *preview = context;
    if (!preview->visit && occurrence.id != CETTA_ATOM_ID_NONE && occurrence.id == preview->last)
        return preview->verdict;
    Bindings solution;
    MatchScanRequest request = {&preview->reader, &solution};
    SpaceMatchOccurrenceVerdict met = match_scan_reader_try(&request, scan, occurrence);
    if (met == SPACE_MATCH_OCCURRENCE_MET) {
        if (preview->visit && !preview->visit(preview->context, preview->reader.arena, &solution))
            met = SPACE_MATCH_OCCURRENCE_FAILED;
        bindings_free(&solution);
    }
    preview->last = occurrence.id;
    preview->verdict = met;
    return met;
}

/* Count, skip or inspect joined occurrences on a private frontier.
 * Only a visitor needs the actual answer environment. */
static bool walk_join(SpaceMatchJoin *join, const Bindings *seed,
        CettaCount limit, CettaCount *size, SpaceMatchVisit visit, void *context, Arena *scratch) {
    while (*size < limit) {
        SpaceMatchProjectionStatus status = space_match_join_advance(join, UINT64_MAX, NULL);
        if (status == SPACE_MATCH_PROJECTION_DONE) return true;
        if (status != SPACE_MATCH_PROJECTION_ROW) return false;
        if (visit) {
            ArenaMark mark = arena_mark(scratch);
            Bindings solution;
            if (!space_match_join_bind(join, seed, &solution)) return false;
            bool ok = visit(context, scratch, &solution);
            bindings_free(&solution);
            arena_reset(scratch, mark);
            if (!ok) return false;
        }
        ++*size;
        space_match_join_take(join);
    }
    return true;
}

static bool preview_stream(SpaceMatchStream *stream, SpaceMatchVisit visit, void *context) {
    if (stream->counted && !stream->remaining) return true;
    SpaceMatchScan copy = {0};
    SpaceMatchJoin *join = NULL;
    if (stream->join) {
        join = space_match_join_clone(stream->join);
        if (!join) return false;
    } else if (!space_match_scan_clone(&stream->scan, &copy)) return false;
    Arena scratch;
    if (!arena_try_init_detached(&scratch)) {
        if (join) space_match_join_free(join);
        else space_match_scan_release(&copy);
        return false;
    }
    ArenaMark mark = arena_mark(&scratch);
    ReadPreview preview = {.reader = stream->reader, .last = CETTA_ATOM_ID_NONE,
                           .visit = visit, .context = context};
    preview.reader.arena = &scratch;
    CettaCount size = 0;
    bool ok = false;
    if (stream->ready) {
        if (visit && !visit(context, &scratch, &stream->selected)) goto done;
        ++size;
        arena_reset(&scratch, mark);
    }
    if (join) {
        ok = walk_join(join, &stream->seed, stream->counted ? stream->remaining : UINT64_MAX,
                       &size, visit, context, &scratch);
        goto done;
    }
    if (preview.reader.retrying) {
        SpaceMatchOccurrenceVerdict retried = preview_record(&preview, &copy, preview.reader.occurrence);
        if (retried == SPACE_MATCH_OCCURRENCE_FAILED) goto done;
        if (retried == SPACE_MATCH_OCCURRENCE_MET) ++size;
        arena_reset(&scratch, mark);
    }
    for (;;) {
        if (stream->counted && size == stream->remaining) {
            ok = true;
            break;
        }
        SpaceMatchScanStep step = space_match_scan_next(&copy, &scratch, preview_record, &preview, NULL);
        if (step != SPACE_MATCH_SCAN_OCCURRENCE) {
            ok = step == SPACE_MATCH_SCAN_END;
            break;
        }
        ++size;
        arena_reset(&scratch, mark);
    }
done:
    arena_free(&scratch);
    if (join) space_match_join_free(join);
    else space_match_scan_release(&copy);
    if (!ok || (cetta_native_memory_failed && cetta_native_memory_failed())) return false;
    if (stream->counted && stream->remaining != size) return false;
    stream->remaining = size;
    stream->counted = true;
    return true;
}

bool space_match_stream_visit(SpaceMatchStream *stream, SpaceMatchVisit visit, void *context) {
    return visit && preview_stream(stream, visit, context);
}

bool space_match_stream_remaining(SpaceMatchStream *stream, CettaCount *out) {
    if (!stream->counted && !preview_stream(stream, NULL, NULL)) return false;
    *out = stream->remaining;
    return true;
}

bool space_match_stream_suffix(const SpaceMatchStream *stream, CettaCount position,
                               SpaceMatchStream *out) {
    if (!stream->counted || position >= stream->remaining) return false;
    *out = (SpaceMatchStream){0};
    if (stream->join) {
        out->join = space_match_join_clone(stream->join);
        if (!out->join) return false;
    } else if (!space_match_scan_clone(&stream->scan, &out->scan)) return false;
    bindings_init(&out->selected);
    if (!bindings_clone(&out->seed, &stream->seed)) goto failed;
    out->reader = stream->reader;
    out->reader.seed = &out->seed;
    out->counted = true;
    out->remaining = stream->remaining - position;
    if (stream->ready) {
        if (!position) {
            if (!bindings_clone(&out->selected, &stream->selected)) goto failed;
            out->ready = true;
        } else --position;
    }
    if (!position) return true;
    if (out->join) {
        CettaCount skipped = 0;
        if (walk_join(out->join, &out->seed, position, &skipped, NULL, NULL, NULL) &&
            skipped == position) return true;
        goto failed;
    }
    /* Skip solutions, not index candidates. A rejected candidate can be
     * interspersed anywhere and does not occupy a position in the queue. */
    Arena scratch;
    if (!arena_try_init_detached(&scratch)) goto failed;
    ArenaMark mark = arena_mark(&scratch);
    out->reader.arena = &scratch;
    while (position) {
        Bindings ignored;
        if (match_scan_next(&out->scan, &out->reader, &ignored) != SPACE_MATCH_SCAN_OCCURRENCE)
            break;
        bindings_free(&ignored);
        arena_reset(&scratch, mark);
        --position;
    }
    arena_free(&scratch);
    out->reader.arena = stream->reader.arena;
    if (!position) return true;
failed:
    space_match_stream_release(out);
    return false;
}

void space_match_stream_keep_first(SpaceMatchStream *stream, CettaCount length) {
    assert(stream->counted && length <= stream->remaining);
    stream->remaining = length;
}
