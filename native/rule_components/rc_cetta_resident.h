#ifndef RC_CETTA_RESIDENT_H
#define RC_CETTA_RESIDENT_H

#include "src/space.h"

/* A borrowed read of closed binary symbol facts in a native Space. Keep the
 * Space and scratch arena live while using it. Each scan opens a pinned
 * occurrence cursor, and a revision change invalidates the read. */
typedef struct {
    Space *space;
    Arena *scratch;
    TermUniverse *universe;
    CettaCount count;
    uint64_t revision, prefix;
} RcResident;

typedef bool (*RcResidentPair)(void *, CettaIndex, SymbolId, SymbolId);
typedef bool (*RcResidentTriple)(void *, SymbolId, SymbolId, SymbolId);

bool rc_resident_open(Space *, Arena *, RcResident *);
bool rc_resident_scan(const RcResident *, SymbolId head, unsigned bound_mask,
                      const SymbolId fields[2], RcResidentPair, void *);

/* Prepare the existing posting index for this bound column.
 * The sample is used only to open the index, and may be absent. */
bool rc_resident_prepare(const RcResident *, SymbolId head, unsigned column, SymbolId sample);

typedef struct {
    uint64_t anchors, projections, candidates, probes, emitted;
    uint64_t first_partner, second_partner;
} RcTriangleWork;

/* Process a suffix of inserts for R(a,b), S(b,c), T(a,c).
 * A set Space and three distinct heads admit the full-triple set observer.
 * The last changed premise owns each delivered triple in rule order.
 * The consumer keeps results provisional until the call succeeds. */
bool rc_resident_resume_triangle(const RcResident *old, SymbolId r, SymbolId s, SymbolId t,
                                 RcResidentTriple, void *, RcResident *next, RcTriangleWork *);

#endif
