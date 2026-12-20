#include "rc_cetta_resident.h"

#include "src/space_match_backend.h"
#include "src/space_path_index.h"

static bool supported_space(const Space *space) {
    return space && space->native.universe && !space->overlay_base && !space->dep_count &&
           !space->native.marked && space_length64(space) == space->native.len &&
           (space->match_backend.kind == SPACE_ENGINE_NATIVE ||
            space->match_backend.kind == SPACE_ENGINE_NATIVE_CANDIDATE_EXACT);
}

static bool pair(const Atom *fact, SymbolId *head, SymbolId fields[2]) {
    if (!fact || fact->kind != ATOM_EXPR || fact->expr.len != 3u)
        return false;
    Atom *const *items = fact->expr.elems;
    if (items[0]->kind != ATOM_SYMBOL || items[1]->kind != ATOM_SYMBOL ||
        items[2]->kind != ATOM_SYMBOL)
        return false;
    *head = atom_symbol_current_id(items[0]);
    fields[0] = atom_symbol_current_id(items[1]);
    fields[1] = atom_symbol_current_id(items[2]);
    return true;
}

static RcResident snapshot(Space *space, Arena *scratch) {
    return (RcResident){space, scratch, space->native.universe, space_length64(space),
                        space_revision(space), space_prefix_epoch(space)};
}

static bool current(const RcResident *reader) {
    return reader && reader->space && reader->universe == reader->space->native.universe &&
           reader->revision == space_revision(reader->space) &&
           reader->prefix == space_prefix_epoch(reader->space);
}

bool rc_resident_open(Space *space, Arena *scratch, RcResident *out) {
    if (!out || !scratch || !supported_space(space))
        return false;
    RcResident captured = snapshot(space, scratch);
    for (CettaIndex i = 0; i < captured.count; ++i) {
        SymbolId head, fields[2];
        if (!pair(space_get_at64(space, i), &head, fields))
            return false;
    }
    if (!current(&captured))
        return false;
    *out = captured;
    return true;
}

static Atom *pattern(Arena *arena, SymbolId head, unsigned mask, const SymbolId fields[2]) {
    Atom *parts[3] = {atom_symbol_id(arena, head), NULL, NULL};
    for (unsigned i = 0; i < 2; ++i) {
        if (mask & (1u << i))
            parts[1u + i] = atom_symbol_id(arena, fields[i]);
        else
            parts[1u + i] = atom_var_with_spelling(arena,
                symbol_intern_cstr(g_symbols, i ? "right" : "left"), (VarId){i + 1u});
    }
    return atom_expr(arena, parts, 3u);
}

bool rc_resident_scan(const RcResident *reader, SymbolId head, unsigned mask,
                      const SymbolId fields[2], RcResidentPair visit, void *data) {
    if (!current(reader) || mask > 3u || !fields || !visit)
        return false;
    ArenaMark mark = arena_mark(reader->scratch);
    Atom *query = pattern(reader->scratch, head, mask, fields);
    SpaceOccurrenceCursor cursor;
    bool ok = space_occurrence_cursor_init_in_slot_order(reader->space, query, &cursor);
    if (ok) {
        for (;;) {
            Atom *atom;
            CettaIndex ordinal;
            SpaceOccurrenceCursorStep state = space_occurrence_cursor_next(&cursor, &ordinal, &atom);
            if (state == SPACE_OCCURRENCE_CURSOR_END)
                break;
            SymbolId actual, values[2];
            if (state != SPACE_OCCURRENCE_CURSOR_ITEM || !pair(atom, &actual, values)) {
                ok = false;
                break;
            }
            if (actual == head && (!(mask & 1u) || fields[0] == values[0]) &&
                (!(mask & 2u) || fields[1] == values[1]) &&
                !visit(data, ordinal, values[0], values[1])) {
                ok = false;
                break;
            }
        }
        space_occurrence_cursor_release(&cursor);
    }
    arena_reset(reader->scratch, mark);
    return ok && current(reader);
}

bool rc_resident_prepare(const RcResident *reader, SymbolId head, unsigned column, SymbolId sample) {
    if (!current(reader) || column > 1u)
        return false;
    ArenaMark mark = arena_mark(reader->scratch);
    SymbolId fields[2] = {SYMBOL_ID_NONE, SYMBOL_ID_NONE};
    fields[column] = sample;
    Atom *query = pattern(reader->scratch, head, 1u << column, fields);
    CettaIndex *positions = NULL;
    CettaCount count = 0;
    bool ok = space_path_index_lead_candidates(reader->space, query, true, &positions, &count);
    free(positions);
    arena_reset(reader->scratch, mark);
    return ok && current(reader);
}

static bool append_extent(const RcResident *old, RcResident *next) {
    if (!old || !supported_space(old->space) || old->universe != old->space->native.universe ||
        old->prefix != space_prefix_epoch(old->space))
        return false;
    RcResident captured = snapshot(old->space, old->scratch);
    if (captured.count < old->count)
        return false;
    for (CettaIndex i = old->count; i < captured.count; ++i) {
        SymbolId actual, fields[2];
        if (!pair(space_get_at64(captured.space, i), &actual, fields))
            return false;
    }
    if (!current(&captured))
        return false;
    *next = captured;
    return true;
}

/* Columns of R(a,b), S(b,c), and T(a,c) in the result. */
static const unsigned columns[3][2] = {{0,1},{1,2},{0,2}};
static const unsigned unbound_column[3] = {2,0,1};

typedef struct {
    SymbolId head;
    SymbolId key;
    unsigned column;
    bool old_only;
} Partner;

static Partner partner(const SymbolId heads[3], unsigned slot, unsigned owner, const SymbolId values[3]) {
    unsigned column = values[columns[slot][0]] == SYMBOL_ID_NONE;
    return (Partner){heads[slot], values[columns[slot][column]], column, slot > owner};
}

static CettaSpacePathDemand *offer(const RcResident *reader, Partner plan, CettaCount *width) {
    SymbolId fields[2] = {SYMBOL_ID_NONE, SYMBOL_ID_NONE};
    fields[plan.column] = plan.key;
    Atom *query = pattern(reader->scratch, plan.head, 1u << plan.column, fields);
    bool wanted = false;
    return space_path_index_offer(reader->space, query, width, &wanted);
}

static bool probe(const RcResident *reader, Partner plan, SymbolId value, CettaIndex ceiling, bool *found) {
    SymbolId fields[2];
    fields[plan.column] = plan.key;
    fields[1u - plan.column] = value;
    ArenaMark mark = arena_mark(reader->scratch);
    Atom *query = pattern(reader->scratch, plan.head, 3u, fields);
    bool ok;
    if (plan.old_only) {
        CettaIndex *positions = NULL;
        CettaIndex count = 0;
        ok = space_match_native_exact_occurrences(reader->space, query, &positions, &count) && count <= 1u;
        *found = ok && count && positions[0] < ceiling;
        free(positions);
    } else {
        ok = space_match_backend_ground_exact_exists_frontier(reader->space, query, found);
    }
    arena_reset(reader->scratch, mark);
    return ok;
}

static bool resume_anchor(const RcResident *reader, const SymbolId heads[3], unsigned owner,
                          CettaIndex ceiling, const SymbolId keys[2], RcResidentTriple visit, void *data,
                          RcTriangleWork *work) {
    ArenaMark mark = arena_mark(reader->scratch);
    SymbolId values[3] = {SYMBOL_ID_NONE, SYMBOL_ID_NONE, SYMBOL_ID_NONE};
    values[columns[owner][0]] = keys[0];
    values[columns[owner][1]] = keys[1];
    unsigned missing = unbound_column[owner];
    Partner left = partner(heads, owner == 0 ? 1u : 0u, owner, values);
    Partner right = partner(heads, owner == 2 ? 1u : 2u, owner, values);
    CettaCount left_width = 0, right_width = 0, count = 0;
    CettaIndex *positions = NULL;
    CettaSpacePathDemand *left_demand = offer(reader, left, &left_width);
    CettaSpacePathDemand *right_demand = offer(reader, right, &right_width);
    bool scan_left = left_width <= right_width;
    bool ok = left_demand && right_demand &&
        space_path_index_demand_occurrences(reader->space,
            scan_left ? left_demand : right_demand, &positions, &count) &&
        count == (scan_left ? left_width : right_width);
    free(left_demand);
    free(right_demand);
    ++work->anchors;
    work->projections += 2u;
    work->candidates += count;
    if (scan_left) ++work->first_partner;
    else ++work->second_partner;
    Partner from = scan_left ? left : right, to = scan_left ? right : left;
    for (CettaIndex i = 0; ok && i < count; ++i) {
        if (from.old_only && positions[i] >= ceiling)
            break;
        SymbolId actual, fields[2];
        if (!pair(space_get_at64(reader->space, positions[i]), &actual, fields) ||
            actual != from.head || fields[from.column] != from.key) {
            ok = false;
            break;
        }
        bool found = false;
        values[missing] = fields[1u - from.column];
        ok = probe(reader, to, values[missing], ceiling, &found);
        ++work->probes;
        if (ok && found) {
            ok = visit(data, values[0], values[1], values[2]) && current(reader);
            ++work->emitted;
        }
    }
    free(positions);
    arena_reset(reader->scratch, mark);
    return ok && current(reader);
}

bool rc_resident_resume_triangle(const RcResident *old, SymbolId r, SymbolId s, SymbolId t,
                                 RcResidentTriple visit, void *data, RcResident *next,
                                 RcTriangleWork *work) {
    RcResident captured;
    if (!old || !old->space || old->space->kind != SPACE_KIND_SET ||
        r == s || r == t || s == t || !visit || !next || !work ||
        !append_extent(old, &captured))
        return false;
    *work = (RcTriangleWork){0};
    const SymbolId heads[3] = {r,s,t};
    for (CettaIndex i = old->count; i < captured.count; ++i) {
        SymbolId head, fields[2];
        if (!pair(space_get_at64(captured.space, i), &head, fields))
            return false;
        unsigned owner = head == r ? 0u : head == s ? 1u : head == t ? 2u : 3u;
        if (owner < 3u && !resume_anchor(&captured, heads, owner, old->count, fields, visit, data, work))
            return false;
    }
    *next = captured;
    return true;
}
