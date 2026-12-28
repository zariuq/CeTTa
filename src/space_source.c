#include "space_source.h"
#include "flat_rows.h"
#include "u64_index.h"
#include "native/mam/cetta_mam_occurrences.h"

#include <pthread.h>
#include <stdlib.h>
#include <string.h>

/* Only terms actually lent to the host acquire an AtomId. Two copies of
 * the same term keep different publication numbers, even when their ids
 * coincide. SpaceFileRuns provides selection, FileOccurrences the order
 * and single-copy law, SparseRanks the conversion in each direction. */
struct SpaceGroundSource {
    _Atomic size_t references;
    CettaFlatRows file;
    TermUniverse *universe;
    pthread_mutex_t lock;
    CettaU64Index rows;
    AtomId *ids;
    uint32_t capacity;
    _Atomic uint32_t used;
};

typedef struct {
    _Atomic size_t references;
    SpaceGroundSource *source;
    uint64_t first;
    CettaCount end;
    CettaSpaceFileMask mask;
    CettaIndex erased[];
} SpaceSourceCut;

struct SpaceSourceRead {
    SpaceSourceCut *cut;
    CettaRowCursor rows;
    CettaIndex physical;
    AtomId current;
    bool started;
};

typedef struct {
    SymbolId id;
    SymbolSpelling text;
} SourceHead;

/* A flat symbol record is data only if the existing definition classifier
 * says so. Compare spellings from the dictionary without interning them. */
static bool admit_record(const CettaSpaceFileField *head, uint32_t arity, void *ctx) {
    if (arity > CETTA_TERM_HDR_DATA_MASK) return false;
    if (arity < 3) return true;
    const SourceHead *known = ctx;
    for (; known->id; ++known)
        if (head->length == known->text.len &&
            !memcmp(head->bytes, known->text.bytes, head->length))
            return space_theory_classify_head_arity(known->id, arity) == SPACE_THEORY_ATOM_DATA;
    return true;
}

static void source_roots(const TermUniverse *u, TermUniverseRootVisit visit,
                         void *ctx, void *owner) {
    const SpaceGroundSource *source = owner;
    (void)u;
    /* Collection happens at a universe safe point. */
    uint32_t n = atomic_load_explicit(&source->used, memory_order_acquire);
    for (uint32_t i = 0; i < n; ++i) visit(ctx, source->ids[i]);
}

SpaceGroundSource *space_source_open(TermUniverse *u, const char *path, const char **error) {
    if (error) *error = "uninitialized ground store";
    if (!u || !g_symbols || !g_builtin_syms.equals_e_left) return NULL;
    if (error) *error = "out of memory";
    SourceHead *theory = calloc((size_t)g_builtin_syms.equals_e_left + 1, sizeof(*theory));
    if (!theory) return NULL;
    size_t n = 0;
    for (SymbolId i = 1; i <= g_builtin_syms.equals_e_left; ++i)
        if (space_theory_is_theory_head(i))
            theory[n++] = (SourceHead){i, symbol_spelling(g_symbols, i)};
    CettaFlatRows file;
    bool opened = cetta_flat_rows_open(&file, path, admit_record, theory, error);
    free(theory);
    if (!opened) return NULL;
    SpaceGroundSource *source = calloc(1, sizeof(*source));
    if (source && !pthread_mutex_init(&source->lock, NULL)) {
        atomic_init(&source->references, 1);
        atomic_init(&source->used, 0);
        cetta_u64_index_init(&source->rows);
        source->file = file;
        source->universe = u;
        if (term_universe_add_root_provider(u, source_roots, source)) return source;
        pthread_mutex_destroy(&source->lock);
    }
    free(source);
    cetta_flat_rows_close(&file);
    if (error) *error = "could not retain ground store";
    return NULL;
}

void space_source_close(SpaceGroundSource *source) {
    if (!source || atomic_fetch_sub_explicit(&source->references, 1, memory_order_acq_rel) != 1)
        return;
    term_universe_remove_root_provider(source->universe, source_roots, source);
    pthread_mutex_destroy(&source->lock);
    cetta_u64_index_free(&source->rows);
    free(source->ids);
    cetta_flat_rows_close(&source->file);
    free(source);
}

CettaCount space_source_size(const SpaceGroundSource *source) {
    return source ? cetta_flat_rows_size(&source->file) : 0;
}

CettaCount space_source_materialized(const SpaceGroundSource *source) {
    return source ? atomic_load_explicit(&source->used, memory_order_acquire) : 0;
}

static AtomId decode_record(SpaceGroundSource *source, CettaRowRef row) {
    CettaRowLoan loan;
    if (!cetta_flat_rows_get(&source->file, row, &loan)) return CETTA_ATOM_ID_NONE;
    uint32_t n = loan.length;
    const CettaSpaceFileField *fields = loan.fields;
    AtomId ids_buf[16] = {0}, *ids = n <= 16 ? ids_buf : calloc(n, sizeof(*ids));
    AtomId id = CETTA_ATOM_ID_NONE;
    if (!ids) goto done;
    for (uint32_t i = 0; i < n; ++i) {
        SymbolId name = symbol_try_intern_bytes(g_symbols,
            (const uint8_t *)fields[i].bytes, fields[i].length);
        if (!name) goto done;
        ids[i] = tu_intern_symbol(source->universe, name);
        if (ids[i] == CETTA_ATOM_ID_NONE) goto done;
    }
    id = tu_expr_from_ids(source->universe, ids, n);
done:
    cetta_flat_rows_return(&loan);
    if (ids != ids_buf) free(ids);
    return id;
}

/* Materialization does not hold a source lock over a call into the term
 * universe. A concurrent reader may have published the same row meanwhile. */
static AtomId publish_record(SpaceGroundSource *source, CettaIndex raw, AtomId id) {
    uint32_t slot;
    if (cetta_u64_index_find(&source->rows, raw, &slot)) return source->ids[slot];
    slot = atomic_load_explicit(&source->used, memory_order_relaxed);
    if (slot == source->capacity) {
        if (slot > UINT32_MAX / 2) return CETTA_ATOM_ID_NONE;
        uint32_t capacity = slot ? slot * 2 : 16;
        AtomId *ids = realloc(source->ids, (size_t)capacity * sizeof(*ids));
        if (!ids) return CETTA_ATOM_ID_NONE;
        source->ids = ids;
        source->capacity = capacity;
    }
    if (cetta_u64_index_insert(&source->rows, raw, slot) != CETTA_GSLT_U32_INDEX_INSERTED_V1)
        return CETTA_ATOM_ID_NONE;
    source->ids[slot] = id;
    atomic_store_explicit(&source->used, slot + 1, memory_order_release);
    return id;
}

static AtomId source_lend(SpaceGroundSource *source, CettaRowRef row) {
    CettaIndex raw = row.index;
    if (!source || raw >= space_source_size(source)) return CETTA_ATOM_ID_NONE;
    uint32_t slot;
    pthread_mutex_lock(&source->lock);
    AtomId id = cetta_u64_index_find(&source->rows, raw, &slot)
        ? source->ids[slot] : CETTA_ATOM_ID_NONE;
    pthread_mutex_unlock(&source->lock);
    if (id != CETTA_ATOM_ID_NONE) return id;
    id = decode_record(source, row);
    if (id != CETTA_ATOM_ID_NONE) {
        pthread_mutex_lock(&source->lock);
        id = publish_record(source, raw, id);
        pthread_mutex_unlock(&source->lock);
    }
    if (id == CETTA_ATOM_ID_NONE)
        space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_ALLOCATION_FAILED);
    return id;
}

AtomId space_source_atom_id(SpaceGroundSource *source, CettaIndex raw) {
    return source_lend(source, (CettaRowRef){.index = raw});
}

/* Only rigid symbol coordinates restrict the offer. A search may use
 * any subset. An exact count needs all non-variable coordinates. */
static bool bind_columns(Atom *const *items, CettaExprLen len, CettaRowProjection *bound) {
    bound->arity = len;
    bound->fixed = true;
    bool exact = true;
    for (CettaExprIndex i = 0; i < len; ++i) {
        const Atom *a = items[i];
        if (a && a->kind == ATOM_VAR && !a->name_key) continue;
        if (!a || a->kind != ATOM_SYMBOL || i > UINT32_MAX ||
            bound->n == CETTA_SPACE_FILE_MAX_ORDER_WIDTH) {
            exact = false;
            continue;
        }
        SymbolSpelling text = {.bytes = atom_symbol_bytes(a), .len = atom_symbol_length(a)};
        bound->cols[bound->n] = (uint32_t)i;
        bound->fields[bound->n++] = (CettaSpaceFileField){text.bytes, text.len};
    }
    return exact;
}

static bool posting(const SpaceGroundSource *source, const Atom *pattern,
                    const CettaSpaceFileMask *mask, CettaRowCursor *out) {
    CettaRowProjection bound = {0};
    if (pattern && pattern->kind == ATOM_EXPR && !atom_structural_may_have_list_carrier(pattern))
        bind_columns(pattern->expr.elems, pattern->expr.len, &bound);
    return cetta_flat_rows_scan(&source->file, &bound, mask, out);
}

bool space_source_count(const Space *space, Atom *const *items, CettaExprLen len,
                        uint64_t *count, CettaIndex *examined) {
    if (!space_reads_source(space) || len > UINT32_MAX) return false;
    CettaRowProjection bound = {0};
    if (!bind_columns(items, len, &bound)) return false;
    CettaSpaceFileMask mask = {.blocked_sorted = space->overlay_removed_base_indices,
                               .blocked_sorted_count = space->overlay_removed_base_len};
    return cetta_flat_rows_count(&space->overlay_base->source->file, &bound,
        space->overlay_base_visible_len, mask.blocked_sorted_count ? &mask : NULL,
        count, examined);
}

CettaCount space_source_positions(SpaceGroundSource *source,
                                   const Atom *pattern, CettaIndex **out) {
    CettaRowCursor rows;
    *out = NULL;
    if (!posting(source, pattern, NULL, &rows)) goto failed;
    uint64_t upper = rows.offer;
    if (upper > SIZE_MAX / sizeof(**out) ||
        (upper && !(*out = malloc((size_t)upper * sizeof(**out))))) {
        cetta_flat_rows_end(&rows);
        goto failed;
    }
    CettaCount n = 0;
    CettaRowRef row;
    CettaRowStep step;
    while ((step = cetta_flat_rows_next(&rows, &row)) == CETTA_ROW_ITEM) (*out)[n++] = row.index;
    cetta_flat_rows_end(&rows);
    if (step == CETTA_ROW_FAILED) {
        free(*out);
        *out = NULL;
        goto failed;
    }
    return n;
failed:
    space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_ALLOCATION_FAILED);
    return 0;
}

bool space_source_equal_start(const Space *space, Atom *atom, CettaIndex *out) {
    if (!space_reads_source(space) || !atom) return false;
    *out = space->overlay_base_visible_len - space->overlay_removed_base_len;
    if (atom->kind != ATOM_EXPR) return true;
    for (CettaExprIndex i = 0; i < atom->expr.len; ++i)
        if (atom->expr.elems[i]->kind != ATOM_SYMBOL) return true;
    /* The caller holds the space for the whole operation, so the removal
     * cut can be borrowed directly. No candidate survives this call. */
    SpaceGroundSource *src = space->overlay_base->source;
    CettaSpaceFileMask mask = {.blocked_sorted = space->overlay_removed_base_indices,
                               .blocked_sorted_count = space->overlay_removed_base_len};
    CettaRowCursor rows;
    if (!posting(src, atom, &mask, &rows)) return false;
    CettaRowRef row;
    bool ok = true;
    CettaRowStep step;
    while ((step = cetta_flat_rows_next(&rows, &row)) == CETTA_ROW_ITEM &&
           row.index < space->overlay_base_visible_len) {
        AtomId id = source_lend(src, row);
        Atom *candidate = id == CETTA_ATOM_ID_NONE ? NULL
            : term_universe_get_atom(src->universe, id);
        if (!candidate) { ok = false; break; }
        if (!atom_eq(candidate, atom)) continue;
        CettaMamHoles holes = {mask.blocked_sorted, mask.blocked_sorted_count};
        *out = row.index - cetta_mam_holes_before(holes, row.index);
        break;
    }
    cetta_flat_rows_end(&rows);
    if (step == CETTA_ROW_FAILED) ok = false;
    if (!ok) space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_ALLOCATION_FAILED);
    return ok;
}

SpaceSourceRead *space_source_read(const Space *space, const Atom *pattern) {
    if (!space_reads_source(space)) return NULL;
    CettaCount n = space->overlay_removed_base_len;
    if (n > (SIZE_MAX - sizeof(SpaceSourceCut)) / sizeof(CettaIndex)) return NULL;
    SpaceSourceCut *cut = calloc(1, sizeof(*cut) + n * sizeof(CettaIndex));
    SpaceSourceRead *r = calloc(1, sizeof(*r));
    if (!cut || !r) { free(cut); free(r); return NULL; }
    atomic_init(&cut->references, 1);
    cut->source = space->overlay_base->source;
    atomic_fetch_add_explicit(&cut->source->references, 1, memory_order_relaxed);
    cut->end = space->overlay_base_visible_len;
    cut->first = space->overlay_base->native.births.first;
    if (n) {
        memcpy(cut->erased, space->overlay_removed_base_indices, n * sizeof(CettaIndex));
        cut->mask.blocked_sorted = cut->erased;
        cut->mask.blocked_sorted_count = n;
    }
    r->cut = cut;
    r->current = CETTA_ATOM_ID_NONE;
    if (!posting(cut->source, pattern, &cut->mask, &r->rows)) {
        space_source_release(r);
        return NULL;
    }
    return r;
}

SpaceSourceRead *space_source_clone(const SpaceSourceRead *r, bool rewind) {
    if (!r || (rewind && r->started)) return NULL;
    SpaceSourceRead *copy = malloc(sizeof(*copy));
    if (copy) {
        *copy = *r;
        if (!cetta_flat_rows_clone(&r->rows, &copy->rows)) {
            free(copy);
            return NULL;
        }
        atomic_fetch_add_explicit(&r->cut->references, 1, memory_order_relaxed);
    }
    return copy;
}

void space_source_release(SpaceSourceRead *r) {
    if (!r) return;
    cetta_flat_rows_end(&r->rows);
    SpaceSourceCut *cut = r->cut;
    if (atomic_fetch_sub_explicit(&cut->references, 1, memory_order_acq_rel) == 1) {
        space_source_close(cut->source);
        free(cut);
    }
    free(r);
}

CettaCount space_source_visible(const SpaceSourceRead *r) {
    return r->cut->end - r->cut->mask.blocked_sorted_count;
}

CettaCount space_source_offer(const SpaceSourceRead *r) {
    CettaCount visible = space_source_visible(r);
    return r->rows.offer < visible ? r->rows.offer : visible;
}

static CettaMamHoles source_holes(const SpaceSourceRead *r) {
    return (CettaMamHoles){r->cut->erased, r->cut->mask.blocked_sorted_count};
}

SpaceOccurrenceCursorStep space_source_next(SpaceSourceRead *r, CettaIndex *out) {
    CettaRowRef row;
    r->started = true;
    r->current = CETTA_ATOM_ID_NONE;
    CettaRowStep step = cetta_flat_rows_next(&r->rows, &row);
    if (step == CETTA_ROW_FAILED) {
        space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_ALLOCATION_FAILED);
        return SPACE_OCCURRENCE_CURSOR_INVALIDATED;
    }
    if (step == CETTA_ROW_END || row.index >= r->cut->end)
        return SPACE_OCCURRENCE_CURSOR_END;
    r->physical = row.index;
    r->current = source_lend(r->cut->source, row);
    if (r->current == CETTA_ATOM_ID_NONE) return SPACE_OCCURRENCE_CURSOR_INVALIDATED;
    if (out) *out = row.index - cetta_mam_holes_before(source_holes(r), row.index);
    return SPACE_OCCURRENCE_CURSOR_ITEM;
}

Atom *space_source_at(const SpaceSourceRead *r, CettaIndex index) {
    if (index >= space_source_visible(r)) return NULL;
    CettaIndex raw = cetta_mam_holes_select(source_holes(r), index);
    AtomId id = space_source_atom_id(r->cut->source, raw);
    return id != CETTA_ATOM_ID_NONE ? term_universe_get_atom(r->cut->source->universe, id) : NULL;
}

AtomId space_source_current(const SpaceSourceRead *r) {
    return r ? r->current : CETTA_ATOM_ID_NONE;
}

uint64_t space_source_ticket(const SpaceSourceRead *r) {
    return r->current == CETTA_ATOM_ID_NONE ? 0 : r->cut->first + r->physical;
}

size_t space_source_bytes(const SpaceSourceRead *r, bool include_cut) {
    size_t bytes = sizeof(*r);
    bytes += cetta_flat_rows_cursor_bytes(&r->rows);
    if (include_cut)
        bytes += sizeof(*r->cut) + r->cut->mask.blocked_sorted_count * sizeof(CettaIndex);
    return bytes;
}
