#ifndef CETTA_SPACE_SOURCE_H
#define CETTA_SPACE_SOURCE_H

#include "space.h"
#include "space_file.h"

/* A closed ground source and a cursor over its rows at a particular
 * visibility cut. The source is shared by the private base of an overlay
 * and its live cursors. No file offset or dictionary entry is an AtomId. */
typedef struct SpaceGroundSource SpaceGroundSource;
typedef struct SpaceSourceRead SpaceSourceRead;

SpaceGroundSource *space_source_open(TermUniverse *universe, const char *path,
                                     const char **error);
void space_source_close(SpaceGroundSource *source);
CettaCount space_source_size(const SpaceGroundSource *source);
CettaCount space_source_materialized(const SpaceGroundSource *source);
AtomId space_source_atom_id(SpaceGroundSource *source, CettaIndex raw);
CettaCount space_source_positions(SpaceGroundSource *source,
                                   const Atom *pattern, CettaIndex **out);

/* A fresh source has no theory, imports, or live capabilities. The
 * workspace's own atoms follow the visible source prefix. */
static inline bool space_reads_source(const Space *space) {
    return space && space->overlay_base && space->overlay_base->source &&
           !space->module_own_view;
}

/* Project a flat count to file columns. The caller must only observe
 * multiplicity. The links track repeated variables in the resolved row.
 * Pass NULL to derive the links here on a bounded row. */
bool space_source_count(const Space *space, Atom *const *items, CettaExprLen len,
                        const CettaMamColumnLinks *links, uint64_t *count, CettaIndex *examined);
/* Exact rows of a resolved symbol pattern, including repeated columns.
 * The caller holds a stable read and requires only bag multiplicity.
 * Each loan of the wanted columns ends when the visitor returns. On
 * success PREFIX is the offset of the workspace additions. */
typedef bool (*SpaceSourceVisit)(void *, const CettaSpaceFileField *);
bool space_source_project(const Space *space, const Atom *pattern, uint64_t wanted,
                          SpaceSourceVisit visit, void *ctx, CettaCount *prefix, size_t *temporary);
/* Earliest live occurrence equal to the given atom in the immutable
 * prefix. A miss returns the prefix length. */
bool space_source_equal_start(const Space *space, Atom *atom, CettaIndex *out);
SpaceSourceRead *space_source_read(const Space *space, const Atom *pattern);
SpaceSourceRead *space_source_clone(const SpaceSourceRead *reader, bool rewind);
void space_source_release(SpaceSourceRead *reader);
CettaCount space_source_visible(const SpaceSourceRead *reader);
CettaCount space_source_offer(const SpaceSourceRead *reader);
SpaceOccurrenceCursorStep space_source_next(SpaceSourceRead *reader, CettaIndex *out);
Atom *space_source_at(const SpaceSourceRead *reader, CettaIndex index);
AtomId space_source_current(const SpaceSourceRead *reader);
uint64_t space_source_ticket(const SpaceSourceRead *reader);
size_t space_source_bytes(const SpaceSourceRead *reader, bool include_cut);
#endif
