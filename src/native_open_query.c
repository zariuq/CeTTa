#include "native_query.h"
#include "space_match_scan.h"
#include "term_molecule.h"
#include "u64_index.h"
#include "stats.h"

#include <stdlib.h>
#include <string.h>

/*
 * Joins over facts holding variables (native_query.h, for a query whose
 * legs read such facts).  The legs are read in the order given, each by a
 * scan of its space (space_match_scan), as the ordinary match reads them:
 * each fact under a fresh frame, so that it is renamed apart, and unified
 * with its pattern by ids (term_molecule.h); a fact a relation keeps as a
 * skeleton and holes is unified as those.  Each solution's effect
 * instances are made by ids as alpha keys, into a relation of deep facts as
 * their holes, and the run makes them when the loops end.  It is admitted
 * only where that changes nothing a leg reads: no instance of an addition
 * meets a pattern read in its target.
 */

enum { NATIVE_OPEN_LEGS = 8u, NATIVE_OPEN_EFFECTS = 4u };

typedef struct {
    AtomId *ids;
    size_t len, cap;
} NativeOpenIds;

typedef struct {
    /* The data's head, and when its target keeps a relation of deep facts
     * for it, that relation's spine, copied: instances fitting it are made
     * as holes. */
    SymbolId head;
    bool by_holes;
    CettaSkeleton spine;
    NativeOpenIds holes;
    size_t hole_facts;
    NativeOpenIds keys;
} NativeOpenEffect;

typedef struct {
    const CettaNativeQuery *query;
    TermUniverse *universe;
    /* Where a leg's scan reads its pattern as the index reads it. */
    Arena *arena;
    /* Live only for consumers that cannot publish ordered writes. */
    Arena *probes;
    CettaMolStore mol;
    /* The frame of the query's own variables, those of its patterns and
     * effects. */
    uint32_t frame;
    AtomId patterns[NATIVE_OPEN_LEGS];
    AtomId data[NATIVE_OPEN_EFFECTS];
    NativeOpenEffect effects[NATIVE_OPEN_EFFECTS];
    uint64_t answers;
    bool declined;
} NativeOpenRun;

static bool native_open_push(NativeOpenIds *ids, const AtomId *items,
                             size_t count) {
    if (ids->len + count > ids->cap) {
        size_t cap = ids->cap ? ids->cap : 64u;
        while (cap < ids->len + count)
            cap *= 2u;
        AtomId *grown = realloc(ids->ids, cap * sizeof(*grown));
        if (!grown)
            return false;
        ids->ids = grown;
        ids->cap = cap;
    }
    memcpy(ids->ids + ids->len, items, count * sizeof(*items));
    ids->len += count;
    return true;
}

/* A solution: each effect's instance made, then one answer. */
static bool native_open_solution(NativeOpenRun *run) {
    size_t effect_count = run->query->consumer == CETTA_NATIVE_QUERY_EFFECTS
        ? run->query->effect_count : 0u;
    for (size_t e = 0u; e < effect_count; e++) {
        NativeOpenEffect *made = &run->effects[e];
        CettaMol data = {run->data[e], run->frame};
        if (made->by_holes) {
            AtomId holes[CETTA_SKELETON_NODES];
            CettaMolResult cut =
                cetta_mol_key_holes(&run->mol, data, &made->spine, holes);
            if (cut == CETTA_MOL_OK) {
                if (!native_open_push(&made->holes, holes, made->spine.holes))
                    return false;
                made->hole_facts++;
                continue;
            }
            if (cut == CETTA_MOL_DECLINE) {
                run->declined = true;
                return false;
            }
        }
        CettaMolNumbering numbering = {.len = 0u};
        AtomId key = CETTA_ATOM_ID_NONE;
        CettaMolResult keyed = cetta_mol_key(&run->mol, data, &numbering, &key);
        if (keyed != CETTA_MOL_OK) {
            run->declined = true;
            return false;
        }
        if (!native_open_push(&made->keys, &key, 1u))
            return false;
    }
    run->answers++;
    return true;
}

typedef struct {
    AtomId id;
    Atom *raw, **fields, *value;
    CettaExprIndex next;
    uint32_t parent;
} NativeProbeNode;

/* The query frame is fixed for this scan. Each plain compound therefore
 * has one probe per AtomId, even when shared between several coordinates.
 * The directory and any substituted fields die with this scan. */
static Atom *native_open_probe_term(NativeOpenRun *run, Atom *raw, AtomId id) {
    if (!atom_has_vars(raw))
        return raw;
    enum { LOCAL_NODES = 8 };
    NativeProbeNode local[LOCAL_NODES], *nodes = local;
    CettaU64Index index = {0};
    uint32_t used = 1u, capacity = LOCAL_NODES, at = 0u;
    nodes[0] = (NativeProbeNode){.id = id, .raw = raw};
    Atom *answer = raw;
    for (;;) {
        NativeProbeNode *node = &nodes[at];
        Atom *term = node->raw;
        if (!node->next) {
            const CettaTermHdr *hdr = tu_hdr(run->universe, node->id);
            if (!term->expr.len || term->expr.elems[0]->kind != ATOM_SYMBOL ||
                !hdr || hdr->tag != ATOM_EXPR ||
                tu_arity(run->universe, node->id) != term->expr.len ||
                !tu_plain_expr(run->universe, node->id, hdr) ||
                !cetta_expr_len_mul_fits_size(term->expr.len, sizeof(Atom *)))
                node->next = term->expr.len;
            else
                node->next = 1u;
        }
        Atom *value = NULL;
        if (node->next == term->expr.len) {
            value = node->fields ? atom_expr(run->probes, node->fields, term->expr.len) : term;
            if (!value) break;
            node->value = value;
            if (!at) {
                answer = value;
                break;
            }
            at = node->parent;
            node = &nodes[at];
            term = node->raw;
        } else {
            CettaExprIndex i = node->next++;
            Atom *child = term->expr.elems[i];
            if (!atom_has_vars(child)) continue;
            AtomId child_id = tu_child(run->universe, node->id, i);
            if (child_id == CETTA_ATOM_ID_NONE) continue;
            if (child->kind == ATOM_VAR) {
                AtomId key = cetta_mol_probe_key(&run->mol, (CettaMol){child_id, run->frame});
                if (key == CETTA_ATOM_ID_NONE) continue;
                value = term_universe_view_atom(run->universe, run->probes, key);
                if (!value) break;
            } else if (child->kind == ATOM_EXPR) {
                uint32_t pos = 1u;
                if (nodes == local) {
                    while (pos < used && nodes[pos].id != child_id) ++pos;
                } else if (!cetta_u64_index_find(&index, child_id, &pos))
                    pos = used;
                if (pos == used) {
                    if (used == capacity) {
                        if (capacity > UINT32_MAX / 2u ||
                            (uint64_t)capacity * 2u * sizeof(*nodes) > SIZE_MAX)
                            goto done;
                        capacity *= 2u;
                        NativeProbeNode *more = arena_alloc(run->probes, capacity * sizeof(*nodes));
                        if (!more) goto done;
                        memcpy(more, nodes, used * sizeof(*nodes));
                        if (nodes == local)
                            for (uint32_t j = 1u; j < used; ++j)
                                if (cetta_u64_index_insert(&index, nodes[j].id, j) !=
                                    CETTA_GSLT_U32_INDEX_INSERTED_V1) goto done;
                        nodes = more;
                    }
                    if (nodes != local && cetta_u64_index_insert(&index, child_id, pos) !=
                        CETTA_GSLT_U32_INDEX_INSERTED_V1) goto done;
                    nodes[used++] = (NativeProbeNode){.id = child_id, .raw = child, .parent = at};
                    at = pos;
                    continue;
                }
                value = nodes[pos].value;
                if (!value) break;
                if (value == nodes[pos].raw) continue;
            } else continue;
        }
        if (value == term->expr.elems[node->next - 1u]) continue;
        if (!node->fields) {
            size_t bytes = term->expr.len * sizeof(*node->fields);
            node->fields = arena_alloc(run->probes, bytes);
            if (!node->fields) break;
            memcpy(node->fields, term->expr.elems, bytes);
        }
        node->fields[node->next - 1u] = value;
    }
done:
    if (capacity > LOCAL_NODES) cetta_u64_index_free(&index);
    return answer;
}

/* Only the selector sees the prior bindings. Unify the original
 * pattern under the query frame, including its aliases, on every hit. */
static Atom *native_open_probe(NativeOpenRun *run, size_t leg) {
    Atom *raw = run->query->patterns[leg];
    if (!leg || !run->probes || raw->kind != ATOM_EXPR)
        return raw;
    Atom *probe = native_open_probe_term(run, raw, run->patterns[leg]);
    if (probe != raw)
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_NATIVE_OPEN_BOUND_PROBE);
    return probe;
}

static bool native_open_leg(NativeOpenRun *run, size_t leg) {
    const CettaNativeQuery *query = run->query;
    if (leg == query->pattern_count)
        return native_open_solution(run);
    Space *space = query->sources ? query->sources[leg] : query->source;
    SpaceMatchScan scan;
    ArenaMark probe_mark = run->probes ? arena_mark(run->probes) : (ArenaMark){0};
    Atom *probe = native_open_probe(run, leg);
    if (space_match_scan_open(&scan, space, run->arena, probe,
                              SPACE_MATCH_SCAN_INDEX_ORDER, NULL) !=
            SPACE_MATCH_CURSOR_READY ||
        space_match_scan_universe(&scan) != run->universe) {
        space_match_scan_release(&scan);
        run->declined = true;
        return false;
    }
    CettaMol pattern = {run->patterns[leg], run->frame};
    /* The pattern aligned with the spine of the kept facts, found when the
     * first of them is met. */
    const CettaSkeleton *aligned_spine = NULL;
    CettaMolAligned aligned;
    CettaMolResult alignment = CETTA_MOL_DECLINE;
    bool ok = true;
    while (ok) {
        SpaceMatchScanOccurrence occurrence;
        SpaceMatchScanStep step = space_match_scan_next_kept(&scan, &occurrence);
        if (step == SPACE_MATCH_SCAN_END)
            break;
        /* An occurrence the loops cannot read by its id declines the run. */
        if (step != SPACE_MATCH_SCAN_OCCURRENCE ||
            (occurrence.id == CETTA_ATOM_ID_NONE && occurrence.kept == SIZE_MAX)) {
            run->declined = true;
            ok = false;
            break;
        }
        CettaMolMark mark = cetta_mol_mark(&run->mol);
        uint32_t frame = cetta_mol_frame(&run->mol);
        CettaMolResult unified;
        if (occurrence.kept != SIZE_MAX) {
            const CettaSkeleton *spine = NULL;
            const AtomId *holes = NULL;
            space_match_scan_kept_fact(&scan, occurrence, &spine, &holes);
            if (spine != aligned_spine) {
                aligned_spine = spine;
                alignment = cetta_mol_align(&run->mol, pattern, spine,
                                            &aligned);
                if (alignment == CETTA_MOL_OK)
                    alignment = cetta_mol_aligned_stable_cells(
                        &run->mol, &aligned, mark);
            }
            unified = alignment == CETTA_MOL_OK
                ? cetta_mol_unify_aligned(&run->mol, &aligned, holes, frame)
                : alignment == CETTA_MOL_FAIL
                    ? CETTA_MOL_FAIL
                    : cetta_mol_unify_kept(&run->mol, pattern, spine, holes,
                                           frame);
        } else {
            unified = cetta_mol_unify(&run->mol, pattern,
                                      (CettaMol){occurrence.id, frame});
        }
        if (unified == CETTA_MOL_DECLINE) {
            run->declined = true;
            ok = false;
        } else if (unified == CETTA_MOL_OK) {
            ok = native_open_leg(run, leg + 1u);
        }
        cetta_mol_undo(&run->mol, mark);
    }
    space_match_scan_release(&scan);
    if (run->probes)
        arena_reset(run->probes, probe_mark);
    return ok;
}

/* Whether an instance of DATA may meet PATTERN, each read apart with every
 * variable free; a walk that cannot tell says it may. */
static bool native_open_may_meet(NativeOpenRun *run, AtomId data,
                                 AtomId pattern) {
    CettaMolMark mark = cetta_mol_mark(&run->mol);
    uint32_t left = cetta_mol_frame(&run->mol);
    uint32_t right = cetta_mol_frame(&run->mol);
    CettaMolResult met = cetta_mol_unify(&run->mol, (CettaMol){data, left},
                                         (CettaMol){pattern, right});
    cetta_mol_undo(&run->mol, mark);
    return met != CETTA_MOL_FAIL;
}

static void native_open_free(NativeOpenRun *run) {
    for (size_t e = 0u; e < NATIVE_OPEN_EFFECTS; e++) {
        free(run->effects[e].holes.ids);
        free(run->effects[e].keys.ids);
    }
    cetta_mol_store_free(&run->mol);
}

CettaNativeQueryStatus cetta_native_open_query_run(
    const CettaNativeQuery *query, Arena *arena,
    CettaNativeQueryResult *result) {
    bool effects = query->consumer == CETTA_NATIVE_QUERY_EFFECTS;
    size_t effect_count = effects ? query->effect_count : 0u;
    TermUniverse *universe = query->source->native.universe;
    if (query->atoms || query->guard_space || query->filter_count ||
        query->inert_head_count ||
        query->distinct_key || query->pattern_count > NATIVE_OPEN_LEGS ||
        effect_count > NATIVE_OPEN_EFFECTS ||
        (!query->count_only && atom_has_vars(query->template_atom)) ||
        (effects && !query->apply))
        return CETTA_NATIVE_QUERY_DECLINED;
    for (size_t i = 0u; i < query->pattern_count; i++) {
        Space *read = query->sources ? query->sources[i] : query->source;
        if (!read || read->native.universe != universe ||
            query->patterns[i]->kind != ATOM_EXPR)
            return CETTA_NATIVE_QUERY_DECLINED;
    }
    /* Additions into sets, which hold an instance as its alpha key. */
    for (size_t e = 0u; e < effect_count; e++) {
        const CettaNativeQueryEffect *made = &query->effects[e];
        if (made->removal || made->refuse_theory_heads ||
            !made->target || !made->data ||
            made->target->native.universe != universe ||
            !space_is_set(made->target))
            return CETTA_NATIVE_QUERY_DECLINED;
    }
    NativeOpenRun run = {.query = query, .universe = universe, .arena = arena};
    cetta_mol_store_init(&run.mol, universe);
    run.frame = cetta_mol_frame(&run.mol);
    /* The patterns and the effects' data are stored as the elements of one
     * term, whose variables the universe numbers together: a variable is
     * one cell of the query's frame wherever it occurs. */
    Atom *parts[1u + NATIVE_OPEN_LEGS + NATIVE_OPEN_EFFECTS];
    size_t part_count = 0u;
    parts[part_count++] = atom_symbol_id(arena, g_builtin_syms.match);
    for (size_t i = 0u; i < query->pattern_count; i++)
        parts[part_count++] = query->patterns[i];
    for (size_t e = 0u; e < effect_count; e++)
        parts[part_count++] = query->effects[e].data;
    Atom *joined = parts[0]
        ? atom_expr(arena, parts, (CettaExprLen)part_count) : NULL;
    AtomId stored = joined
        ? term_universe_store_atom_id(universe, arena, joined)
        : CETTA_ATOM_ID_NONE;
    bool admitted = stored != CETTA_ATOM_ID_NONE &&
        tu_arity(universe, stored) == (CettaExprLen)part_count &&
        cetta_mol_touch(&run.mol, (CettaMol){stored, run.frame}) ==
            CETTA_MOL_OK;
    for (size_t i = 0u; admitted && i < query->pattern_count; i++)
        run.patterns[i] = tu_child(universe, stored, (CettaExprIndex)(1u + i));
    for (size_t e = 0u; admitted && e < effect_count; e++) {
        Atom *data = query->effects[e].data;
        run.data[e] = tu_child(universe, stored,
                               (CettaExprIndex)(1u + query->pattern_count + e));
        NativeOpenEffect *made = &run.effects[e];
        made->head = data->kind == ATOM_EXPR && data->expr.len > 0u &&
                data->expr.elems[0]->kind == ATOM_SYMBOL
            ? atom_symbol_current_id(data->expr.elems[0]) : SYMBOL_ID_NONE;
        made->by_holes = admitted && made->head != SYMBOL_ID_NONE &&
            query->apply_holes &&
            space_dense_deep_spine(query->effects[e].target, made->head,
                                   &made->spine) &&
            cetta_skeleton_len(&made->spine) == data->expr.len;
        /* No instance meets a pattern its target is read by, through any
         * view of it. */
        Space *target = space_mutation_target(query->effects[e].target);
        for (size_t i = 0u; admitted && i < query->pattern_count; i++) {
            Space *read = query->sources ? query->sources[i] : query->source;
            if (space_mutation_target(read) == target &&
                native_open_may_meet(&run, run.data[e], run.patterns[i]))
                admitted = false;
        }
    }
    if (!admitted) {
        native_open_free(&run);
        return CETTA_NATIVE_QUERY_DECLINED;
    }
    /* The only remaining consumers count or return one constant per
     * solution. Effect instances must keep their original delivery order. */
    Arena probes;
    if (!effects && query->pattern_count > 1u) {
        static _Thread_local int enabled = -1;
        if (enabled < 0) {
            const char *ref = getenv("CETTA_OPEN_QUERY_KEYS_REFERENCE");
            enabled = !ref || !*ref || strcmp(ref, "0") == 0;
        }
        if (enabled && arena_try_init_detached(&probes))
            run.probes = &probes;
    }
    bool done = native_open_leg(&run, 0u);
    if (run.probes)
        arena_free(run.probes);
    /* The effects, made once the loops have read everything. */
    bool made_effects = false;
    for (size_t e = 0u; done && e < effect_count; e++) {
        const CettaNativeQueryEffect *effect = &query->effects[e];
        NativeOpenEffect *made = &run.effects[e];
        if (made->keys.len) {
            made_effects = true;
            done = query->apply(query->apply_context, effect, made->keys.ids,
                                made->keys.len);
        }
        if (done && made->hole_facts) {
            made_effects = true;
            done = query->apply_holes(query->apply_context, effect, made->head,
                                      &made->spine, made->holes.ids,
                                      made->hole_facts);
        }
    }
    uint64_t answers = run.answers;
    bool declined = run.declined;
    native_open_free(&run);
    if (!done)
        return made_effects && !declined ? CETTA_NATIVE_QUERY_FAILED
                                         : CETTA_NATIVE_QUERY_DECLINED;
    if (!query->count_only) {
        Atom *collection = cetta_expr_len_mul_fits_size((CettaExprLen)answers,
                                                        sizeof(Atom *))
            ? atom_expr_builder_begin(arena, (CettaExprLen)answers) : NULL;
        if (!collection)
            return made_effects ? CETTA_NATIVE_QUERY_FAILED
                                : CETTA_NATIVE_QUERY_DECLINED;
        for (uint64_t index = 0u; index < answers; index++)
            collection->expr.elems[index] = query->template_atom;
        result->collection = atom_expr_builder_finish(arena, collection);
        if (!result->collection)
            return made_effects ? CETTA_NATIVE_QUERY_FAILED
                                : CETTA_NATIVE_QUERY_DECLINED;
    }
    result->answers = answers;
    return CETTA_NATIVE_QUERY_DONE;
}
