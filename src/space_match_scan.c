#include "space_match_scan.h"
#include "space_source.h"

#include "native_memory.h"
#include "petta_semantics.h"
#include "shared_transition.h"

#include <stdlib.h>
#include <string.h>

void space_source_wait_finish(SpaceSourceWait *wait) {
    bool parks = !cetta_guard_any_space_held();
    unsigned parked = parks ? cetta_shared_transition_park() : 0u;
    if (wait->wait)
        wait->wait(wait->context);
    space_source_wait_clear(wait);
    if (parks)
        cetta_shared_transition_resume(parked);
}

/* Module order over a space with an imported prefix reads the space's own
 * occurrences, then its imported prefix, then the dependencies' occurrences. */
enum {
    SPACE_MATCH_SCAN_OWN = 0,
    SPACE_MATCH_SCAN_IMPORTED,
    SPACE_MATCH_SCAN_DEPENDENCIES,
    SPACE_MATCH_SCAN_DONE,
};

struct SpaceMatchScanModule {
    /* The imported prefix's occurrences are those below imported_len; a
     * dependency's occurrences are those from dependency_base. */
    CettaIndex imported_len;
    CettaIndex dependency_base;
    /* A second reader of the occurrences, opened with the first, which reads the
     * imported prefix after the own occurrences. */
    SpaceOccurrenceCursor imported;
    uint8_t phase;
    bool occurrences_done;
    /* The first dependency occurrence, read before the imported prefix. */
    bool held;
    SpaceMatchScanOccurrence held_occurrence;
};

void space_match_scan_init_empty(SpaceMatchScan *scan) {
    space_occurrence_cursor_init_empty(&scan->cursor);
    scan->module = NULL;
    scan->universe = NULL;
    scan->open = false;
}

static bool space_match_scan_engine_native(const Space *space) {
    return space && !space->source && (!space->overlay_base || space_reads_source(space) || space_layer_has_cursor(space)) &&
           (space->match_backend.kind == SPACE_ENGINE_NATIVE ||
            space->match_backend.kind == SPACE_ENGINE_NATIVE_CANDIDATE_EXACT);
}

bool space_match_scan_admits(const Space *space) {
    if (!space_match_scan_engine_native(space))
        return false;
    if (!space_has_dependencies(space))
        return true;
    CETTA_SCOPED_SPACE_OBSERVE(linked, space);
    uint32_t dependencies = space_dependency_count(space);
    for (uint32_t d = 0u; d < dependencies; d++) {
        const Space *dependency = space_dependency_at(space, d);
        if (!space_match_scan_engine_native(dependency) || dependency->overlay_base ||
            dependency->native.universe != space->native.universe)
            return false;
    }
    return true;
}

bool space_match_scan_reads_as_engine(const Space *space) {
    return space_match_scan_admits(space) && !space->overlay_base &&
        !space_has_dependencies(space) && space_imported_length(space) == 0u;
}

static void space_match_scan_module_free(SpaceMatchScanModule *module) {
    if (!module)
        return;
    space_occurrence_cursor_release(&module->imported);
    free(module);
}

static SpaceMatchScanModule *space_match_scan_module_new(void) {
    SpaceMatchScanModule *module = malloc(sizeof(*module));
    if (!module)
        return NULL;
    memset(module, 0, sizeof(*module));
    space_occurrence_cursor_init_empty(&module->imported);
    module->dependency_base = UINT64_MAX;
    return module;
}

SpaceMatchCursorStatus space_match_scan_open(
    SpaceMatchScan *scan, Space *space, Arena *arena, Atom *pattern,
    SpaceMatchScanOrder order, Atom **selector_out) {
    space_match_scan_init_empty(scan);
    Atom *selector = match_index_selector(arena, pattern, NULL);
    if (selector_out)
        *selector_out = selector;
    if (!selector)
        return SPACE_MATCH_CURSOR_FAILED;
    space_look_ask_matches(space, selector);
    CETTA_LOOK_COVER(asked);
    CETTA_SCOPED_SPACE_OBSERVE(moment, space);
    /* In module order the occurrence-ordered cursor already reads the own occurrences,
     * then each dependency's; only an imported prefix, read after the own
     * occurrences, needs the module's phases. */
    bool module_order = order == SPACE_MATCH_SCAN_MODULE_ORDER;
    CettaIndex imported_len = module_order ? space_imported_length(space) : 0u;
    SpaceMatchScanModule *module = NULL;
    if (imported_len != 0u) {
        module = space_match_scan_module_new();
        if (!module)
            return SPACE_MATCH_CURSOR_FAILED;
    }
    bool opened = order == SPACE_MATCH_SCAN_NEWEST_FIRST
        ? space_occurrence_cursor_init_newest(space, selector, &scan->cursor)
        : module_order
        ? space_occurrence_cursor_init_in_slot_order(space, selector,
                                                    &scan->cursor)
        : order == SPACE_MATCH_SCAN_ARRIVAL_ORDER
        ? space_occurrence_cursor_init_in_arrival_order(space, selector,
                                                       &scan->cursor)
        : space_occurrence_cursor_init(space, selector, &scan->cursor);
    if (opened && module) {
        module->imported_len = imported_len;
        module->dependency_base =
            space_occurrence_cursor_dependency_base(&scan->cursor);
        /* The imported prefix is read after the own occurrences, at the point the
         * scan opened: its reader is opened now, on the same pin. */
        opened = space_occurrence_cursor_clone_unstarted(&scan->cursor,
                                                         &module->imported);
    }
    if (!opened) {
        /* The scan is left empty, as it began. */
        space_match_scan_module_free(module);
        space_occurrence_cursor_release(&scan->cursor);
        return SPACE_MATCH_CURSOR_DECLINED;
    }
    scan->module = module;
    scan->universe = space_occurrence_cursor_universe(&scan->cursor);
    scan->reads_evidence = space_reads_type_evidence(space);
    scan->open = true;
    return SPACE_MATCH_CURSOR_READY;
}

SpaceMatchCursorStatus space_match_scan_open_snapshot(
    SpaceMatchScan *scan, const SpaceHeadSnapshot *snapshot, const Atom *pattern,
    CettaIndex first) {
    space_match_scan_init_empty(scan);
    if (!pattern || pattern->kind != ATOM_EXPR || !pattern->expr.len ||
        pattern->expr.elems[0]->kind != ATOM_SYMBOL ||
        !space_head_snapshot_scan(snapshot, atom_symbol_current_id(pattern->expr.elems[0]),
                                  pattern->expr.len, first, &scan->cursor))
        return SPACE_MATCH_CURSOR_DECLINED;
    scan->universe = space_occurrence_cursor_universe(&scan->cursor);
    scan->open = true;
    return SPACE_MATCH_CURSOR_READY;
}

SpaceMatchCursorStatus space_match_scan_open_positions(
    SpaceMatchScan *scan, Space *space, CettaIndex *positions,
    CettaCount count) {
    space_match_scan_init_empty(scan);
    CETTA_SCOPED_SPACE_OBSERVE(moment, space);
    if (!space_occurrence_cursor_init_positions(space, positions, count,
                                                &scan->cursor)) {
        space_occurrence_cursor_release(&scan->cursor);
        return SPACE_MATCH_CURSOR_DECLINED;
    }
    scan->universe = space_occurrence_cursor_universe(&scan->cursor);
    scan->reads_evidence = space_reads_type_evidence(space);
    scan->open = true;
    return SPACE_MATCH_CURSOR_READY;
}

static bool space_match_scan_copy(const SpaceMatchScan *src,
                                  SpaceMatchScan *dst, bool unstarted) {
    space_match_scan_init_empty(dst);
    if (!src || !src->open)
        return false;
    bool occurrences = unstarted
        ? space_occurrence_cursor_clone_unstarted(&src->cursor, &dst->cursor)
        : space_occurrence_cursor_clone(&src->cursor, &dst->cursor);
    SpaceMatchScanModule *module = NULL;
    if (occurrences && src->module) {
        module = space_match_scan_module_new();
        occurrences = module != NULL;
    }
    if (occurrences && module) {
        const SpaceMatchScanModule *from = src->module;
        module->imported_len = from->imported_len;
        module->dependency_base = from->dependency_base;
        if (!unstarted) {
            module->phase = from->phase;
            module->occurrences_done = from->occurrences_done;
            module->held = from->held;
            module->held_occurrence = from->held_occurrence;
        }
        /* The imported reader is open until the prefix is read; a scan
         * from the start reads it again from its start. */
        if (unstarted || from->phase <= SPACE_MATCH_SCAN_IMPORTED)
            occurrences = unstarted
                ? space_occurrence_cursor_clone_unstarted(&from->imported,
                                                          &module->imported)
                : space_occurrence_cursor_clone(&from->imported,
                                                &module->imported);
    }
    if (!occurrences) {
        space_match_scan_module_free(module);
        space_occurrence_cursor_release(&dst->cursor);
        return false;
    }
    dst->module = module;
    dst->universe = src->universe;
    dst->reads_evidence = src->reads_evidence;
    dst->open = true;
    return true;
}

bool space_match_scan_clone_unstarted(const SpaceMatchScan *src,
                                      SpaceMatchScan *dst) {
    return space_match_scan_copy(src, dst, true);
}

bool space_match_scan_clone(const SpaceMatchScan *src, SpaceMatchScan *dst) {
    return space_match_scan_copy(src, dst, false);
}

static SpaceMatchScanStep space_match_scan_cursor_next(
    SpaceOccurrenceCursor *cursor, SpaceMatchScanOccurrence *occurrence) {
    occurrence->kept = SIZE_MAX;
    return space_match_scan_step(
        space_occurrence_cursor_next_id(cursor, &occurrence->index, &occurrence->id));
}

/* Module order over the composed reader, whose occurrences come in slot order: the
 * imported prefix (passed over here), the own occurrences, then the dependencies'
 * occurrences, the first of which waits while the imported prefix is read. */
SpaceMatchScanStep space_match_scan_next_in_module_order(
    SpaceMatchScan *scan, SpaceMatchScanOccurrence *occurrence) {
    SpaceMatchScanModule *module = scan->module;
    for (;;) {
        switch (module->phase) {
        case SPACE_MATCH_SCAN_OWN: {
            SpaceMatchScanStep step =
                space_match_scan_cursor_next(&scan->cursor, occurrence);
            if (step != SPACE_MATCH_SCAN_OCCURRENCE && step != SPACE_MATCH_SCAN_END)
                return step;
            if (step == SPACE_MATCH_SCAN_END) {
                module->occurrences_done = true;
                module->phase = SPACE_MATCH_SCAN_IMPORTED;
                continue;
            }
            if (occurrence->index < module->imported_len)
                continue;
            if (occurrence->index >= module->dependency_base) {
                module->held = true;
                module->held_occurrence = *occurrence;
                module->phase = SPACE_MATCH_SCAN_IMPORTED;
                continue;
            }
            return SPACE_MATCH_SCAN_OCCURRENCE;
        }
        case SPACE_MATCH_SCAN_IMPORTED: {
            SpaceMatchScanStep step =
                space_match_scan_cursor_next(&module->imported, occurrence);
            if (step != SPACE_MATCH_SCAN_OCCURRENCE && step != SPACE_MATCH_SCAN_END)
                return step;
            if (step == SPACE_MATCH_SCAN_OCCURRENCE &&
                occurrence->index < module->imported_len)
                return step;
            /* The reader's later occurrences are own occurrences and dependency occurrences,
             * read already. */
            space_occurrence_cursor_release(&module->imported);
            module->phase = SPACE_MATCH_SCAN_DEPENDENCIES;
            continue;
        }
        case SPACE_MATCH_SCAN_DEPENDENCIES: {
            if (module->held) {
                module->held = false;
                *occurrence = module->held_occurrence;
                return SPACE_MATCH_SCAN_OCCURRENCE;
            }
            if (!module->occurrences_done) {
                SpaceMatchScanStep step =
                    space_match_scan_cursor_next(&scan->cursor, occurrence);
                if (step != SPACE_MATCH_SCAN_END)
                    return step;
            }
            module->occurrences_done = true;
            module->phase = SPACE_MATCH_SCAN_DONE;
            return SPACE_MATCH_SCAN_END;
        }
        default:
            return SPACE_MATCH_SCAN_END;
        }
    }
}

SpaceMatchScanStep space_match_scan_next(
    SpaceMatchScan *scan, Arena *arena, SpaceMatchExtend extend,
    void *matcher, SpaceMatchScanOccurrence *occurrence_out) {
    for (;;) {
        SpaceMatchScanOccurrence occurrence;
        SpaceMatchScanStep step = space_match_scan_next_occurrence(scan, &occurrence);
        if (step != SPACE_MATCH_SCAN_OCCURRENCE)
            return step;
        /* An occurrence the pattern does not meet leaves nothing in the arena: the
         * scan holds one occurrence's work at a time, not the occurrences it read. */
        ArenaMark mark = arena ? arena_mark(arena) : (ArenaMark){0};
        SpaceMatchOccurrenceVerdict verdict = extend(matcher, scan, occurrence);
        if (verdict == SPACE_MATCH_OCCURRENCE_MET) {
            if (occurrence_out)
                *occurrence_out = occurrence;
            return SPACE_MATCH_SCAN_OCCURRENCE;
        }
        if (verdict == SPACE_MATCH_OCCURRENCE_FAILED)
            return SPACE_MATCH_SCAN_FAILED;
        if (arena)
            arena_reset(arena, mark);
    }
}

SpaceMatchOccurrenceVerdict space_match_scan_bind(
    const SpaceMatchScan *scan, SpaceMatchScanOccurrence occurrence,
    Atom *pattern, const Bindings *seed, Arena *arena, Bindings *out,
    CettaFrameIdentity *opening) {
    const TermUniverse *universe = space_match_scan_universe(scan);
    /* A stored variable belongs to this occurrence alone. A ground
     * occurrence needs no fresh identity, even when it occurs twice. */
    CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
    CettaFrameIdentity epoch = CETTA_FRAME_IDENTITY_NONE;
    if (occurrence.id == CETTA_ATOM_ID_NONE ||
        (tu_has_vars(universe, occurrence.id) &&
         !cetta_frame_identity_scope_try(&frame_identity_scope, &epoch)))
        return SPACE_MATCH_OCCURRENCE_FAILED;
    Bindings bindings;
    bindings_init(&bindings);
    if (seed && !bindings_try_merge_live(&bindings, seed)) {
        bindings_free(&bindings);
        return SPACE_MATCH_OCCURRENCE_FAILED;
    }
    if (!match_atoms_atom_id_epoch(pattern, universe, occurrence.id, &bindings, arena, epoch)) {
        bindings_free(&bindings);
        return cetta_native_memory_failed && cetta_native_memory_failed()
            ? SPACE_MATCH_OCCURRENCE_FAILED : SPACE_MATCH_OCCURRENCE_UNMET;
    }
    if (opening) *opening = epoch;
    bindings_move(out, &bindings);
    return SPACE_MATCH_OCCURRENCE_MET;
}

Atom *space_match_scan_occurrence_view(const SpaceMatchScan *scan, Arena *arena,
                                SpaceMatchScanOccurrence occurrence) {
    if (!scan || occurrence.id == CETTA_ATOM_ID_NONE)
        return NULL;
    /* The universe owns the view and its retention: a strict space keeps
     * nothing for an occurrence it lends, another space keeps an occurrence's decode from
     * its fourth read. */
    const Space *space = space_match_scan_space(scan);
    /* A copy given with type evidence is read with it, from the space that
     * holds it: a dependency's copy from the dependency. */
    if (__builtin_expect(scan->reads_evidence, 0)) {
        Atom *decorated = space_occurrence_cursor_decorated_copy(
            &scan->cursor, occurrence.index, occurrence.id, arena);
        if (decorated)
            return decorated;
    }
    return space && space->strict
        ? term_universe_view_atom_rented(space_match_scan_universe(scan),
                                         arena, occurrence.id)
        : term_universe_view_atom(space_match_scan_universe(scan), arena,
                                  occurrence.id);
}

Atom *space_match_scan_occurrence_atom(const SpaceMatchScan *scan, Arena *arena,
                                SpaceMatchScanOccurrence occurrence) {
    if (!scan || occurrence.id == CETTA_ATOM_ID_NONE)
        return NULL;
    if (__builtin_expect(scan->reads_evidence, 0)) {
        Atom *decorated = space_occurrence_cursor_decorated_copy(
            &scan->cursor, occurrence.index, occurrence.id, arena);
        if (decorated)
            return decorated;
    }
    return term_universe_scoped_atom(space_match_scan_universe(scan), arena,
                                     occurrence.id);
}

bool space_match_scan_lends_kept(const SpaceMatchScan *scan) {
    return scan && (scan->cursor.source_ops ||
                    space_occurrence_cursor_lends_kept(&scan->cursor));
}

bool space_match_scan_wait(const SpaceMatchScan *scan) {
    const SpaceSourceCursorOps *source = scan->cursor.source_ops;
    SpaceSourceWait wait = {0};
    if (!source || !source->pending_wait ||
        !source->pending_wait(scan->cursor.source_state, &wait))
        return false;
    space_source_wait_finish(&wait);
    return true;
}

bool space_match_scan_may_wait(const Space *space) {
    const SpaceMatchBackendOps *ops =
        space && space->match_backend.kind == SPACE_ENGINE_SOURCE
        ? space->match_backend.ops : NULL;
    return ops && ops->occurrence_ops && ops->occurrence_ops->pending_wait;
}

size_t space_match_scan_accounted_bytes(const SpaceMatchScan *scan,
                                        bool include_view) {
    if (!scan || !scan->open)
        return 0u;
    size_t bytes = space_occurrence_cursor_accounted_bytes(&scan->cursor,
                                                           include_view);
    if (scan->module)
        bytes += sizeof(*scan->module) +
            space_occurrence_cursor_accounted_bytes(&scan->module->imported,
                                                    false);
    return bytes;
}

bool space_match_scan_shares_view(const SpaceMatchScan *a,
                                  const SpaceMatchScan *b) {
    return a && b && a->open && b->open &&
           a->cursor.occurrences == b->cursor.occurrences;
}

void space_match_scan_release(SpaceMatchScan *scan) {
    if (!scan)
        return;
    space_match_scan_module_free(scan->module);
    /* A released reader is empty again. */
    space_occurrence_cursor_release(&scan->cursor);
    scan->module = NULL;
    scan->universe = NULL;
    scan->open = false;
}
