#include "source_input_view_v1.h"
#include "src/eval.h"
#include "src/library.h"
#include "src/native_handle.h"
#include "src/space.h"
#include "src/space_match_backend.h"
#include "src/space_path_index.h"
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

#define KIND "cetta.source-input-view.v1"
typedef struct {
    _Atomic size_t references;
    Arena storage;
    Atom *source;
    SpaceHeadSnapshot snapshot;
    bool plain_prefix;
    _Atomic bool scalar_projections;
    CettaCount candidates,lent;
} InputView;

void cetta_source_input_view_release_v1(void *raw) {
    InputView *view = raw;
    if (!view || atomic_fetch_sub_explicit(&view->references, 1u, memory_order_acq_rel) != 1u)
        return;
    space_head_snapshot_release(&view->snapshot);
    arena_free(&view->storage);free(view);
}

static bool input_view_retain(InputView *view) {
    size_t refs = atomic_load_explicit(&view->references, memory_order_relaxed);
    while (refs && refs != SIZE_MAX) {
        if (atomic_compare_exchange_weak_explicit(&view->references, &refs, refs + 1u,
                memory_order_relaxed, memory_order_relaxed))
            return true;
    }
    return false;
}

static void retain_input(const void *resource, void *receiver) {
    InputView *view = (InputView *)resource;
    if (input_view_retain(view))
        *(InputView **)receiver = view;
}

void *cetta_source_input_view_retain_v1(CettaLibraryContext *ctx, Atom *owner) {
    InputView *view = NULL;
    cetta_native_handle_read_owned(ctx, owner, KIND, retain_input, &view);
    return view;
}
static Atom *error(Arena *a,Atom *head,const char *message) {
    return atom_error(a,head,atom_string(a,message));
}
static Atom *form(Arena *a,const char *head,Atom *value) {
    Atom *parts[]={atom_symbol(a,head),value};return atom_expr(a,parts,2u);
}
static SymbolId occurrence_head(Atom *atom) {
    if(atom&&atom->kind==ATOM_SYMBOL)return atom_symbol_current_id(atom);
    if(atom&&atom->kind==ATOM_EXPR&&atom->expr.len&&atom->expr.elems[0]->kind==ATOM_SYMBOL)
        return atom_symbol_current_id(atom->expr.elems[0]);
    return SYMBOL_ID_NONE;
}

static bool read_scalar(const Atom *atom, CettaSourceScalarV1 *value) {
    if (!atom || atom->kind != ATOM_GROUNDED) return false;
    if (atom->ground.gkind == GV_STRING) {
        *value = (CettaSourceScalarV1){.kind = CETTA_SOURCE_STRING_V1,
            .bytes = atom->ground.sval, .length = atom_string_len(atom)};
        return true;
    }
    if (atom->ground.gkind == GV_INT) {
        *value = (CettaSourceScalarV1){.kind = CETTA_SOURCE_INTEGER_V1,
            .integer = atom->ground.ival};
        return true;
    }
    return false;
}

static bool input_snapshot_capture(InputView *view, Space *space) {
    CETTA_SCOPED_SPACE_OBSERVE(read, space);
    if (!space_head_snapshot_init(space, &view->snapshot))
        return false;
    view->plain_prefix = space_head_snapshot_prefix_intact(&view->snapshot);
    return true;
}

static bool input_snapshot_live_exact(const SpaceHeadSnapshot *snapshot) {
    CETTA_SCOPED_SPACE_OBSERVE(read, snapshot->cursor.space);
    return space_head_snapshot_prefix_intact(snapshot) &&
           space_contains_only_exact_atoms(snapshot->cursor.space) &&
           space_head_snapshot_prefix_intact(snapshot);
}

static bool input_snapshot_held_exact(const SpaceHeadSnapshot *snapshot) {
    SpaceOccurrenceCursor cursor;
    /* A head snapshot keeps its full cursor at the start. Copy that
     * position because rewinding a detached prefix is a different read. */
    if (!space_occurrence_cursor_clone(&snapshot->cursor, &cursor))
        return false;
    SpaceOccurrenceCursorStep step;
    Atom *atom = NULL;
    do {
        step = space_occurrence_cursor_next(&cursor, NULL, &atom);
    } while (step == SPACE_OCCURRENCE_CURSOR_ITEM && atom &&
             space_atom_is_exact_indexable(atom));
    space_occurrence_cursor_release(&cursor);
    return step == SPACE_OCCURRENCE_CURSOR_END;
}

static bool projection_supported(InputView *view) {
    if (!view || !view->plain_prefix)
        return false;
    if (atomic_load_explicit(&view->scalar_projections, memory_order_acquire))
        return true;
    /* A live exact prefix proves the held one exact. After a replacement or
     * an inexact append, consult the existing pin for a cold admission. */
    const SpaceHeadSnapshot *snapshot = &view->snapshot;
    if (!input_snapshot_live_exact(snapshot) && !input_snapshot_held_exact(snapshot))
        return false;
    atomic_store_explicit(&view->scalar_projections, true, memory_order_release);
    return true;
}

static bool visit_input_from(void *raw, CettaIndex first, const char *const *names,
    size_t count, CettaSourceFactV1 visit, void *receiver) {
    InputView *view = raw;
    if (!count) return true;
    if (!projection_supported(view)) return false;
    if (count > SIZE_MAX / sizeof(SymbolId)) return false;
    SymbolId *heads = malloc(count * sizeof(*heads));
    if (!heads) return false;
    for (size_t i = 0u; i < count; ++i) heads[i] = symbol_intern_cstr(g_symbols, names[i]);
    SpaceOccurrenceCursor cursor;
    if (!space_head_snapshot_select_from(&view->snapshot, heads, count, first, &cursor)) {
        free(heads);
        return false;
    }
    bool ok = true;
    Atom *atom;
    SpaceOccurrenceCursorStep step;
    while ((step = space_occurrence_cursor_next(&cursor, NULL, &atom)) == SPACE_OCCURRENCE_CURSOR_ITEM) {
        SymbolId head = occurrence_head(atom);
        size_t relation = 0u;
        while (relation < count && head != heads[relation]) ++relation;
        if (relation == count) continue;
        if (atom->kind != ATOM_EXPR || atom->expr.len > 256u) {
            ok = false;
            break;
        }
        CettaSourceScalarV1 columns[UINT8_MAX];
        size_t width = atom->expr.len - 1u;
        for (size_t i = 0u; ok && i < width; ++i)
            ok = read_scalar(atom->expr.elems[i + 1u], &columns[i]);
        if (!ok || !visit(receiver, relation, columns, width)) {
            ok = false;
            break;
        }
    }
    space_occurrence_cursor_release(&cursor);
    free(heads);
    return ok && step == SPACE_OCCURRENCE_CURSOR_END;
}

static bool visit_input(void *raw, const char *const *names, size_t count,
                        CettaSourceFactV1 visit, void *receiver) {
    return visit_input_from(raw, 0u, names, count, visit, receiver);
}

static bool projection_prefix(void *raw, CettaSourcePrefixV2 *stamp) {
    InputView *view = raw;
    SpaceMatchProjectionPrefix prefix;
    if (!space_match_projection_prefix(&view->snapshot, &prefix)) return false;
    *stamp = (CettaSourcePrefixV2){prefix.instance_id, prefix.prefix_epoch, prefix.ceiling};
    return true;
}

static SpaceMatchProjectionPrefix matcher_prefix(CettaSourcePrefixV2 prefix) {
    return (SpaceMatchProjectionPrefix){prefix.instance_id, prefix.prefix_epoch, prefix.ceiling};
}

static bool visit_input_suffix(void *raw, CettaSourcePrefixV2 before,
    const char *const *names, size_t count, CettaSourceFactV1 visit, void *receiver) {
    InputView *view = raw;
    return space_match_projection_extends(&view->snapshot, matcher_prefix(before)) &&
        visit_input_from(raw, before.ceiling, names, count, visit, receiver);
}

typedef struct {
    Arena arena;
    SpaceMatchProjectionCursor *cursor;
    InputView *view;
    CettaSourceExecutionStatusV1 terminal;
} InputProjection;

static void close_projection(void *raw) {
    InputProjection *projection = raw;
    if (!projection) return;
    space_match_projection_free(projection->cursor);
    arena_free(&projection->arena);
    cetta_source_input_view_release_v1(projection->view);
    free(projection);
}

static VarId projection_var(uint32_t slot) { return var_id_from_base((uint64_t)slot + 1u); }

static void *open_projection_from(void *raw, const CettaSourcePrefixV2 *before,
    const CettaSourcePatternV1 *patterns, size_t count, const uint32_t *variables, size_t width) {
    InputView *view = raw;
    if (!view || !count ||
        count > SIZE_MAX / sizeof(Atom *) || width > SIZE_MAX / sizeof(VarId))
        return NULL;
    if (before && !space_match_projection_extends(&view->snapshot, matcher_prefix(*before)))
        return NULL;
    if (!projection_supported(view)) return NULL;
    InputProjection *projection = calloc(1u, sizeof(*projection));
    if (!projection) return NULL;
    if (!input_view_retain(view)) {
        free(projection);
        return NULL;
    }
    projection->view = view;
    Arena *arena = &projection->arena;
    arena_init(arena);
    Atom **queries = arena_alloc(arena, count * sizeof(*queries));
    VarId *fields = width ? arena_alloc(arena, width * sizeof(*fields)) : NULL;
    for (size_t i = 0u; i < width; ++i) fields[i] = projection_var(variables[i]);
    Space *space = view->snapshot.cursor.space;
    bool indexed = !before && space_head_snapshot_prefix_intact(&view->snapshot);
    SymbolId spelling = symbol_intern_cstr(g_symbols, "input-field");
    for (size_t i = 0u; i < count; ++i) {
        const CettaSourcePatternV1 *pattern = &patterns[i];
        if (pattern->width > UINT8_MAX) goto failed;
        Atom *parts[UINT8_MAX + 1u];
        parts[0] = atom_symbol(arena, pattern->head);
        for (size_t j = 0u; j < pattern->width; ++j) {
            const CettaSourceFieldV1 *field = &pattern->fields[j];
            if (field->variable) parts[j + 1u] = atom_var_with_spelling(arena, spelling, projection_var(field->slot));
            else if (field->literal.kind == CETTA_SOURCE_STRING_V1)
                parts[j + 1u] = atom_string_n(arena, field->literal.bytes, field->literal.length);
            else if (field->literal.kind == CETTA_SOURCE_INTEGER_V1)
                parts[j + 1u] = atom_int(arena, field->literal.integer);
            else goto failed;
        }
        queries[i] = atom_expr(arena, parts, pattern->width + 1u);
        if (indexed) {
            CETTA_SCOPED_SPACE_OBSERVE(read, space);
            if (space_head_snapshot_prefix_intact(&view->snapshot))
                space_path_index_prepare_projection(space, pattern->columns, pattern->column_count);
        }
    }
    projection->cursor = before
        ? space_match_projection_open_delta(&view->snapshot, matcher_prefix(*before),
            queries, count, fields, width)
        : space_match_projection_open(&view->snapshot, queries, count, fields, width);
    if (projection->cursor) return projection;
failed:
    close_projection(projection);
    return NULL;
}

static void *open_projection(void *raw, const CettaSourcePatternV1 *patterns, size_t count,
                             const uint32_t *variables, size_t width) {
    return open_projection_from(raw, NULL, patterns, count, variables, width);
}

static void *open_projection_delta(void *raw, CettaSourcePrefixV2 before,
    const CettaSourcePatternV1 *patterns, size_t count, const uint32_t *variables, size_t width) {
    return open_projection_from(raw, &before, patterns, count, variables, width);
}

typedef struct {
    CettaSourceBindingV1 visit;
    void *receiver;
    CettaSourceWitnessV2 witnesses;
    bool unsupported_scalar;
} ProjectionVisit;

static bool visit_projection_values(Atom *const *atoms, size_t count,
    const CettaIndex *occurrences, size_t reads, void *raw) {
    ProjectionVisit *visitor = raw;
    CettaSourceScalarV1 values[UINT8_MAX];
    if (count > UINT8_MAX) {
        visitor->unsupported_scalar = true;
        return false;
    }
    for (size_t i = 0u; i < count; ++i)
        if (!read_scalar(atoms[i], &values[i])) {
            visitor->unsupported_scalar = true;
            return false;
        }
    return visitor->witnesses
        ? visitor->witnesses(visitor->receiver, values, count, occurrences, reads)
        : visitor->visit(visitor->receiver, values, count);
}

static bool visit_projection(Atom *const *atoms, size_t count, void *raw) {
    return visit_projection_values(atoms, count, NULL, 0u, raw);
}

static CettaSourceExecutionStatusV1 finish_projection(InputProjection *projection,
    SpaceMatchProjectionStatus status, bool unsupported_scalar) {
    switch (status) {
    case SPACE_MATCH_PROJECTION_PAUSED: return CETTA_SOURCE_PAUSED_V1;
    case SPACE_MATCH_PROJECTION_DONE:
        projection->terminal = CETTA_SOURCE_DONE_V1;
        break;
    case SPACE_MATCH_PROJECTION_DECLINED:
        projection->terminal = CETTA_SOURCE_DECLINED_V1;
        break;
    case SPACE_MATCH_PROJECTION_STOPPED:
        projection->terminal = unsupported_scalar ? CETTA_SOURCE_DECLINED_V1
                                                 : CETTA_SOURCE_UNAVAILABLE_V1;
        break;
    default:
        projection->terminal = CETTA_SOURCE_UNAVAILABLE_V1;
        break;
    }
    /* Only the suspended matcher needs its frontier and posting pins.
     * The capture still owns the bytes lent to this invocation. */
    space_match_projection_free(projection->cursor);
    projection->cursor = NULL;
    return projection->terminal;
}

static CettaSourceExecutionStatusV1 advance_projection(void *raw, uint64_t budget,
    CettaSourceBindingV1 visit, void *receiver, uint64_t *used) {
    InputProjection *projection = raw;
    if (used) *used = 0u;
    if (!projection->cursor) return projection->terminal;
    ProjectionVisit callback = {.visit = visit, .receiver = receiver};
    SpaceMatchProjectionStatus status = space_match_projection_advance(projection->cursor,
        budget, visit_projection, &callback, used);
    return finish_projection(projection, status, callback.unsupported_scalar);
}

static CettaSourceExecutionStatusV1 advance_witnesses(void *raw, uint64_t budget,
    CettaSourceWitnessV2 visit, void *receiver, uint64_t *used) {
    InputProjection *projection = raw;
    if (used) *used = 0u;
    if (!projection->cursor) return projection->terminal;
    ProjectionVisit callback = {.receiver = receiver, .witnesses = visit};
    SpaceMatchProjectionStatus status = space_match_projection_advance_witnesses(
        projection->cursor, budget, visit_projection_values, &callback, used);
    return finish_projection(projection, status, callback.unsupported_scalar);
}

const CettaSourceInputPortV1 cetta_source_input_port_v1 = {
    visit_input, open_projection, advance_projection, close_projection,
};

const CettaSourceInputPortV2 cetta_source_input_port_v2 = {
    &cetta_source_input_port_v1, projection_prefix, visit_input_suffix,
    open_projection_delta, advance_witnesses,
};

typedef struct {
    Arena *arena;
    Atom **answers;
    size_t count, capacity;
    bool failed;
} InputMatches;

static bool collect_match(Atom *const *values, size_t count, void *raw) {
    InputMatches *matches = raw;
    if (matches->count == UINT32_MAX) goto failed;
    if (matches->count == matches->capacity) {
        size_t next = matches->capacity ? matches->capacity * 2u : 16u;
        if (next < matches->capacity || next > SIZE_MAX / sizeof(*matches->answers)) goto failed;
        Atom **grown = realloc(matches->answers, next * sizeof(*matches->answers));
        if (!grown) goto failed;
        matches->answers = grown;
        matches->capacity = next;
    }
    Atom *tuple = atom_expr_builder_begin(matches->arena, (CettaExprLen)count);
    if (!tuple) goto failed;
    for (size_t i = 0u; i < count; ++i) {
        tuple->expr.elems[i] = atom_deep_copy(matches->arena, values[i]);
        if (!tuple->expr.elems[i]) goto failed;
    }
    tuple = atom_expr_builder_finish(matches->arena, tuple);
    if (!tuple) goto failed;
    matches->answers[matches->count++] = tuple;
    return true;
failed:
    matches->failed = true;
    return false;
}

static Atom *project_input(CettaLibraryContext *ctx, Arena *a, Atom *head,
                           Atom **args, uint32_t nargs) {
    const InputView *view = nargs == 3u ? cetta_native_handle_get_owned(ctx, KIND, args[0]) : NULL;
    if (!view || !args[1] || args[1]->kind != ATOM_EXPR || !args[2] || args[2]->kind != ATOM_EXPR)
        return error(a, head, "expected an input view, a tuple of patterns and a tuple of variables");
    Atom *patterns = args[1], *names = args[2];
    size_t width = names->expr.len;
    VarId *variables = width ? calloc(width, sizeof(*variables)) : NULL;
    if (width && !variables) return error(a, head, "input projection allocation failed");
    for (size_t i = 0u; i < width; ++i) {
        if (names->expr.elems[i]->kind != ATOM_VAR) {
            free(variables);
            return error(a, head, "input projection expects variables");
        }
        variables[i] = names->expr.elems[i]->var_id;
    }
    ArenaMark mark = arena_mark(a);
    InputMatches matches = {.arena = a};
    bool done = space_match_native_project_snapshot(&view->snapshot, patterns->expr.elems,
        patterns->expr.len, variables, width, collect_match, &matches);
    free(variables);
    Atom *answer = done ? atom_expr(a, matches.answers, (CettaExprLen)matches.count) : NULL;
    free(matches.answers);
    if (answer) return form(a, "SourceInputMatchesV1", answer);
    arena_reset(a, mark);
    return done || matches.failed ? error(a, head, "input projection allocation failed")
                                  : atom_symbol(a, "SourceInputMatchDeclinedV1");
}

Atom *cetta_source_input_view_dispatch_v1(CettaLibraryContext *ctx,Arena *a,
    Atom *head,Atom **args,uint32_t nargs) {
    if(atom_is_symbol(head,"__cetta_lib_source_input_capture_v1")) {
        if(nargs!=1u||!args[0]||args[0]->kind!=ATOM_GROUNDED||args[0]->ground.gkind!=GV_SPACE)
            return error(a,head,"input capture expects a Space");
        InputView *view=calloc(1,sizeof(*view));
        if(!view)return error(a,head,"input view allocation failed");
        atomic_init(&view->references, 1u);
        atomic_init(&view->scalar_projections, false);
        arena_init(&view->storage);
        view->source=atom_deep_copy(&view->storage,args[0]);
        if(!view->source||!input_snapshot_capture(view,eval_operand_space(args[0],false))) {
            cetta_source_input_view_release_v1(view);return atom_symbol(a,"SourceInputCopyV1");
        }
        uint64_t id;
        if(!cetta_native_handle_alloc(ctx,KIND,view,cetta_source_input_view_release_v1,&id)) {
            cetta_source_input_view_release_v1(view);return error(a,head,"input view publication failed");
        }
        Atom *owner=cetta_native_handle_owned_atom(ctx,a,KIND,id);
        if(!owner){cetta_native_handle_close(ctx,KIND,id);return error(a,head,"input owner allocation failed");}
        return form(a,"SourceInputViewV1",owner);
    }
    if(atom_is_symbol(head,"__cetta_lib_source_input_record_v1")) {
        InputView *view=nargs==1u?cetta_native_handle_get_owned(ctx,KIND,args[0]):NULL;
        if(!view)return error(a,head,"expected a live captured input view");
        Atom *parts[]={atom_symbol(a,"SourceInputViewRecordV1"),
            atom_int(a,(int64_t)view->snapshot.cursor.ceiling),atom_int(a,(int64_t)view->candidates),atom_int(a,(int64_t)view->lent)};
        return atom_expr(a,parts,4u);
    }
    if (atom_is_symbol(head, "__cetta_lib_source_input_match_v1"))
        return project_input(ctx, a, head, args, nargs);
    if(!atom_is_symbol(head,"__cetta_lib_source_input_occurrences_v1"))return NULL;
    InputView *view=nargs==2u?cetta_native_handle_get_owned(ctx,KIND,args[0]):NULL;
    Atom *names=nargs==2u?args[1]:NULL;
    if(!view||!names||names->kind!=ATOM_EXPR)return error(a,head,"expected an input view and a tuple of head names");
    size_t count=names->expr.len;
    SymbolId *heads=count?malloc(count*sizeof(*heads)):NULL;
    if(count&&!heads)return error(a,head,"head selection allocation failed");
    for(size_t i=0;i<count;i++) {
        Atom *name=names->expr.elems[i];
        if(!name||name->kind!=ATOM_GROUNDED||name->ground.gkind!=GV_STRING||strlen(name->ground.sval)!=atom_string_len(name)) {
            free(heads);return error(a,head,"input heads must be strings without NUL");
        }
        heads[i]=atom_symbol_current_id(atom_symbol(a,name->ground.sval));
    }
    SpaceOccurrenceCursor cursor;
    if(!space_head_snapshot_select(&view->snapshot,heads,count,&cursor)) {
        free(heads);return error(a,head,"captured input selection failed");
    }
    Atom **values=NULL;size_t length=0,capacity=0;Atom *atom=NULL;
    view->candidates=0u;view->lent=0u;
    SpaceOccurrenceCursorStep step;
    while((step=space_occurrence_cursor_next(&cursor,NULL,&atom))==SPACE_OCCURRENCE_CURSOR_ITEM) {
        view->candidates++;
        SymbolId actual=occurrence_head(atom);bool selected=false;
        for(size_t i=0;!selected&&i<count;i++)selected=actual==heads[i];
        if(!selected)continue;
        if(length==UINT32_MAX){step=SPACE_OCCURRENCE_CURSOR_INVALIDATED;break;}
        if(length==capacity) {
            size_t next=capacity?capacity*2u:16u;
            if(next<capacity||next>SIZE_MAX/sizeof(*values)){step=SPACE_OCCURRENCE_CURSOR_INVALIDATED;break;}
            Atom **grown=realloc(values,next*sizeof(*values));
            if(!grown){step=SPACE_OCCURRENCE_CURSOR_INVALIDATED;break;}values=grown;capacity=next;
        }
        values[length++]=atom_deep_copy(a,atom);view->lent++;
    }
    space_occurrence_cursor_release(&cursor);free(heads);
    Atom *result=step==SPACE_OCCURRENCE_CURSOR_END?atom_expr(a,values,(CettaExprLen)length):
        error(a,head,"captured input enumeration did not complete");
    free(values);return result;
}
