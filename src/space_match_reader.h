#ifndef CETTA_SPACE_MATCH_READER_H
#define CETTA_SPACE_MATCH_READER_H

#include "space_match_scan.h"

/* A reader borrows the seed, pattern and destination arena. Its scan
 * pins the occurrences and determines their order. A successful pull
 * transfers exactly one extended environment. If binding cannot finish,
 * the occurrence remains selected for retry. */
typedef struct {
    Atom *pattern;
    const Bindings *seed;
    Arena *arena;
    SpaceMatchScanOccurrence occurrence;
    CettaFrameIdentity opening;
    bool retrying;
} MatchScanReader;

typedef struct {
    MatchScanReader *reader;
    Bindings *out;
} MatchScanRequest;

static inline SpaceMatchOccurrenceVerdict match_scan_reader_try(
    void *raw, const SpaceMatchScan *scan, SpaceMatchScanOccurrence occurrence) {
    MatchScanRequest *request = raw;
    MatchScanReader *reader = request->reader;
    SpaceMatchOccurrenceVerdict result = space_match_scan_bind(
        scan, occurrence, reader->pattern, reader->seed, reader->arena, request->out, &reader->opening);
    reader->retrying = result == SPACE_MATCH_OCCURRENCE_FAILED;
    reader->occurrence = occurrence;
    return result;
}

static inline SpaceMatchScanStep match_scan_next(SpaceMatchScan *scan,
        MatchScanReader *reader, Bindings *out) {
    MatchScanRequest request = {reader, out};
    if (reader->retrying) {
        SpaceMatchOccurrenceVerdict retry = match_scan_reader_try(&request, scan, reader->occurrence);
        if (retry == SPACE_MATCH_OCCURRENCE_FAILED) return SPACE_MATCH_SCAN_FAILED;
        if (retry == SPACE_MATCH_OCCURRENCE_MET) return SPACE_MATCH_SCAN_OCCURRENCE;
    }
    return space_match_scan_next(scan, NULL, match_scan_reader_try, &request, NULL);
}

/* A pinned stream for a structural pattern whose candidate records
 * remain closed and unchanged under the caller's syntax. Open in place.
 * The stream cannot be moved while its reader borrows its seed. */
typedef struct {
    SpaceMatchScan scan;
    SpaceMatchJoin *join;
    MatchScanReader reader;
    Bindings seed, selected;
    CettaCount remaining;
    bool ready, counted;
} SpaceMatchStream;

SpaceMatchCursorStatus space_match_stream_open(SpaceMatchStream *, Space *,
    Arena *, Atom *resolved, const Bindings *seed, SpaceMatchScanOrder order);
SpaceMatchCursorStatus space_match_stream_open_join(SpaceMatchStream *, Space *,
    Atom *const *patterns, size_t count, const Bindings *seed, SpaceMatchScanOrder order);
SpaceMatchScanStep space_match_join_next(SpaceMatchJoin *, const Bindings *seed, Bindings *out);
/* The next binding stays selected until its continuation is ready. */
SpaceMatchScanStep space_match_stream_peek(SpaceMatchStream *);
void space_match_stream_take(SpaceMatchStream *, Bindings *out);
bool space_match_stream_remaining(SpaceMatchStream *, CettaCount *out);
/* Each visit borrows its solution and scratch arena until it returns.
 * Inspection does not produce or advance an execution continuation. */
typedef bool (*SpaceMatchVisit)(void *context, Arena *scratch, Bindings *solution);
bool space_match_stream_visit(SpaceMatchStream *, SpaceMatchVisit, void *context);
/* Split a counted stream without mutating its pin. First construct a
 * suffix at a logical solution position. Only shorten the original
 * after all consumers of the split have been prepared. */
bool space_match_stream_suffix(const SpaceMatchStream *stream, CettaCount position,
                               SpaceMatchStream *out);
void space_match_stream_keep_first(SpaceMatchStream *stream, CettaCount length);
void space_match_stream_release(SpaceMatchStream *);

#endif
