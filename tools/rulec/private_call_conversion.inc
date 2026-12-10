/* Project a successful comparison into navigation and checked redex proposals.
 * Shared trace nodes are visited at each position where they are used. */
#include "native/gslt_reference_layout.h"

typedef enum { CONVERSION_TRACE, CONVERSION_FUNCTION, CONVERSION_RETURN } ConversionTaskKind;
typedef struct {
    ConversionTaskKind kind;
    TbTerm trace;
    size_t return_count;
    bool right;
} ConversionTask;

typedef struct {
    ConversionTask *pending;
    size_t pending_count, pending_capacity;
    RankedSink *sink;
} ConversionTrace;

static bool conversion_push(RankedRead *read, ConversionTrace *t, ConversionTask task) {
    if (t->pending_count == t->pending_capacity) {
        ConversionTask *grown = ranked_grow(t->pending, &t->pending_capacity,
            t->pending_count + 1, sizeof *t->pending);
        if (!grown) { read->allocation_failed = true; return false; }
        t->pending = grown;
    }
    t->pending[t->pending_count++] = task;
    return true;
}

static bool conversion_emit(RankedRead *read, ConversionTrace *t, CettaRankedConversionStepV1 step) {
    return tb_work_tick(&read->observation.ctx->S) && ranked_deliver(read, t->sink, step);
}

static bool conversion_slot(RankedRead *read, TbTerm atom, size_t *slot, const Field **field) {
    static const char legacy_prefix[] = "PcCmpSlot";
    TbStore *s = &read->observation.ctx->S;
    *field = NULL;
    if (!TB_IS_SYM(atom)) return false;
    size_t length = tb_sym_len(s, atom), constructor, physical;
    const char *name = s->syms.names[TB_SYM_VAL(atom)];
    if (cetta_gslt_port_ordinal(name, length, &constructor, &physical)) {
        if (constructor >= constructor_count || physical >= constructors[constructor].arity) {
            read->wrong_layout = true;
            return false;
        }
        const Constructor *ctor = &constructors[constructor];
        const uint8_t *slots;
        if (!ranked_slots(read, ctor, &slots)) return false;
        *slot = slots ? slots[physical] : physical;
        if (slots) *field = &ctor->fields[physical];
        return true;
    }
    const size_t offset = sizeof legacy_prefix - 1;
    if (!read->port && length > offset && !memcmp(name, legacy_prefix, offset) &&
        cetta_gslt_ordinal(name + offset, length - offset, slot)) return true;
    read->wrong_layout = true;
    return false;
}

static bool conversion_side(TbStore *s, TbTerm atom, bool *right) {
    *right = atom == tb_sym_intern(s, "Right");
    return *right || atom == tb_sym_intern(s, "Left");
}

static CettaRankedBinderV1 conversion_binder(TbStore *s, TbTerm atom) {
    uint32_t term = ranked_sort("Tm"), type = ranked_sort("Tp");
    if (term < sort_count && atom == ranked_sort_term(s, term)) return CETTA_RANKED_TERM_BINDER_V1;
    if (type < sort_count && atom == ranked_sort_term(s, type)) return CETTA_RANKED_TYPE_BINDER_V1;
    return CETTA_RANKED_NO_BINDER_V1;
}

static bool conversion_enter(RankedRead *read, ConversionTrace *t,
                             CettaRankedConversionStepV1 step, TbTerm body) {
    ConversionTask leave = {.kind = CONVERSION_RETURN, .return_count = 1};
    return conversion_emit(read, t, step) && conversion_push(read, t, leave) &&
        conversion_push(read, t, (ConversionTask){.trace = body});
}

/* A stopped head's frames are stored inner first. Walk the outer arguments
 * first so every function edge is entered and left just once. */
static bool conversion_spine(RankedRead *read, ConversionTrace *t, TbTerm node, TbTerm end) {
    TbStore *s = &read->observation.ctx->S;
    const size_t base = t->pending_count;
    if (!conversion_push(read, t, (ConversionTask){.kind = CONVERSION_RETURN})) return false;
    do {
        if (!tb_work_tick(s)) return false;
        ConversionTask frame = {.kind = CONVERSION_FUNCTION, .trace = tb_kid(s, node, 0)};
        if (!conversion_push(read, t, frame)) return false;
        node = tb_kid(s, node, 1);
    } while (tb_has_tag_arity(s, node, pc_TAG_PcCmpSpine_2, 2));
    if (node != end) return false;
    t->pending[t->pending_count - 1].kind = CONVERSION_TRACE;
    t->pending[base].return_count = t->pending_count - base - 2;
    return true;
}

static bool walk_conversion(RankedRead *read, ConversionTrace *t, TbTerm trace) {
    TbStore *s = &read->observation.ctx->S;
    TbTerm end = tb_sym_intern(s, "PcEnd");
    const CettaRankedViewV1 *view = read->view;
    if (!conversion_push(read, t, (ConversionTask){.trace = trace})) return false;
    while (t->pending_count) {
        if (!tb_work_tick(s) || (view->interrupted && view->interrupted(view->context))) return false;
        ConversionTask next = t->pending[--t->pending_count];
        if (next.kind == CONVERSION_RETURN) {
            if (next.return_count && !conversion_emit(read, t, (CettaRankedConversionStepV1){
                    .op = CETTA_RANKED_CONVERSION_RETURN_V1,
                    .action.return_count = next.return_count})) return false;
            continue;
        }
        if (next.kind == CONVERSION_FUNCTION &&
            !conversion_emit(read, t, (CettaRankedConversionStepV1){
                .op = CETTA_RANKED_CONVERSION_FUNCTION_V1})) return false;
        TbTerm node = next.trace;
        if (node == end) continue;
        if (tb_has_tag_arity(s, node, pc_TAG_PcCmpSeq_2, 2) ||
            tb_has_tag_arity(s, node, pc_TAG_PcHeadSequence_2, 2)) {
            ConversionTask first = {.trace = tb_kid(s, node, 0), .right = next.right};
            ConversionTask rest = {.trace = tb_kid(s, node, 1), .right = next.right};
            if (!conversion_push(read, t, rest) || !conversion_push(read, t, first)) return false;
        } else if (tb_has_tag_arity(s, node, pc_TAG_PcLazyTrace_3, 3)) {
            ConversionTask left = {.trace = tb_kid(s, node, 0)};
            ConversionTask right = {.trace = tb_kid(s, node, 1), .right = true};
            ConversionTask rest = {.trace = tb_kid(s, node, 2)};
            if (!conversion_push(read, t, rest) || !conversion_push(read, t, right) ||
                !conversion_push(read, t, left)) return false;
        } else if (tb_has_tag_arity(s, node, pc_TAG_PcCmpRetry_2, 2)) {
            if (!conversion_push(read, t, (ConversionTask){.trace = tb_kid(s, node, 1)})) return false;
        } else if (tb_has_tag_arity(s, node, pc_TAG_PcCmpSpine_2, 2)) {
            if (!conversion_spine(read, t, node, end)) return false;
        } else if (tb_has_tag_arity(s, node, pc_TAG_PcCmpField_2, 2)) {
            CettaRankedConversionStepV1 step = {.op = CETTA_RANKED_CONVERSION_FIELD_V1};
            const Field *field;
            if (!conversion_slot(read, tb_kid(s, node, 0), &step.action.field.slot, &field)) return false;
            TbTerm child = tb_kid(s, node, 1);
            if (tb_has_tag_arity(s, child, pc_TAG_PcCmpUnder_2, 2)) {
                TbTerm binder = tb_kid(s, child, 0);
                if (field && (field->binder_sort == UINT32_MAX ||
                              binder != ranked_sort_term(s, field->binder_sort))) return false;
                step.action.field.binder = conversion_binder(s, binder);
                child = tb_kid(s, child, 1);
                if (!step.action.field.binder || !tb_has_tag_arity(s, child, TB_TAG_LAM, 1)) return false;
                child = tb_kid(s, child, 0);
            } else if (field && field->binder_sort != UINT32_MAX) return false;
            if (!conversion_enter(read, t, step, child)) return false;
#ifdef pc_TAG_PcCmpEta_5
        } else if (tb_has_tag_arity(s, node, pc_TAG_PcCmpEta_5, 5)) {
            CettaRankedConversionStepV1 step = {.op = CETTA_RANKED_CONVERSION_ETA_V1};
            const Constructor *ctor = ranked_packed_constructor(s, tb_kid(s, node, 3));
            if (!ctor || !conversion_side(s, tb_kid(s, node, 0), &step.action.eta.right)) return false;
            if (!strcmp(ctor->source_name, "Lam")) step.action.eta.binder = CETTA_RANKED_TERM_BINDER_V1;
            else if (!strcmp(ctor->source_name, "TypeLam")) step.action.eta.binder = CETTA_RANKED_TYPE_BINDER_V1;
            else return false;
            TbTerm body = tb_kid(s, node, 4);
            if (!tb_has_tag_arity(s, body, TB_TAG_LAM, 1) ||
                !conversion_enter(read, t, step, tb_kid(s, body, 0))) return false;
#endif
        } else {
            CettaRankedConversionStepV1 step = {.op = CETTA_RANKED_CONVERSION_HEAD_V1};
            bool right = next.right;
            if (tb_has_tag_arity(s, node, pc_TAG_PcDefinitionUse_7, 7) &&
                !conversion_side(s, tb_kid(s, node, 0), &right)) return false;
            step.action.head.right = right;
            TbTerm tail;
            if (!head_step(read, node, &step.action.head.step, &tail) ||
                !conversion_emit(read, t, step) ||
                !conversion_push(read, t, (ConversionTask){.trace = tail, .right = right})) return false;
        }
    }
    return true;
}

static bool conversion_steps(RankedRead *read, TbTerm proof, RankedSink *sink) {
    ConversionTrace trace = {.sink = sink};
    bool complete = walk_conversion(read, &trace, proof);
    free(trace.pending);
    return complete;
}

typedef struct {
    CettaRankedConversionReceiveV1 receive;
    void *context;
    bool *equal;
} RankedConversionResult;

typedef struct {
    RankedRead *read;
    CettaRankedConversionStepV1 *steps;
    size_t count, capacity;
} RankedConversionArray;

static bool ranked_collect_conversion(void *opaque, CettaRankedConversionStepV1 step, uint64_t work) {
    (void)work;
    RankedConversionArray *array = opaque;
    if (array->count == array->capacity) {
        CettaRankedConversionStepV1 *grown = ranked_grow(array->steps, &array->capacity,
            array->count + 1, sizeof *array->steps);
        if (!grown) {
            array->read->allocation_failed = true;
            return false;
        }
        array->steps = grown;
    }
    array->steps[array->count++] = step;
    return true;
}

static CettaRankedStatusV1 ranked_conversion(RankedRead *read, const TbList *answers,
                                            bool equal, void *receiver) {
    RankedConversionResult *result = receiver;
    if (!equal) return CETTA_RANKED_READY_V1;
    TbStore *s = &read->observation.ctx->S;
    RankedConversionArray array = {.read = read};
    CettaRankedStatusV1 status = ranked_project(read, tb_result_field(s, answers->items[0], 2, 1),
        conversion_steps, ranked_collect_conversion, &array);
    if (status == CETTA_RANKED_READY_V1 &&
        !result->receive(result->context, array.steps, array.count, s->work_used))
        status = CETTA_RANKED_UNAVAILABLE_V1;
    free(array.steps);
    *result->equal = status == CETTA_RANKED_READY_V1;
    return status;
}

static CettaRankedStatusV1 observe_conversion_with(const CettaRankedViewV1 *view,
    CettaRankedPortLookupV1 port, const char *sort,
    CettaRankedTermV1 left, CettaRankedTermV1 right, uint64_t work,
    CettaRankedConversionReceiveV1 receive, void *receiver, bool *equal, uint64_t *work_used) {
    if (!equal || !work_used || !receive) return CETTA_RANKED_WRONG_LAYOUT_V1;
    *equal = false;
    RankedConversionResult result = {receive, receiver, equal};
    return ranked_run(view, port, sort, left, right, work, ranked_conversion, &result, work_used);
}

static CettaRankedStatusV1 observe_conversion(const CettaRankedViewV1 *view, const char *sort,
    CettaRankedTermV1 left, CettaRankedTermV1 right, uint64_t work,
    CettaRankedConversionReceiveV1 receive, void *receiver, bool *equal, uint64_t *work_used) {
    return observe_conversion_with(view, NULL, sort, left, right, work, receive, receiver, equal, work_used);
}

#if PC_NAMED_SPINE
static CettaRankedStatusV1 ranked_conversion_named(const CettaRankedNamedViewV1 *view,
    const char *sort, CettaRankedTermV1 left, CettaRankedTermV1 right, uint64_t work,
    CettaRankedConversionReceiveV1 receive, void *receiver, bool *equal, uint64_t *work_used) {
    if (equal) *equal = false;
    if (work_used) *work_used = 0;
    if (!view || !view->port) return CETTA_RANKED_WRONG_LAYOUT_V1;
    return observe_conversion_with(&view->storage, view->port, sort, left, right, work, receive,
                                   receiver, equal, work_used);
}

static CettaRankedStatusV1 ranked_conversion_offer(RankedRead *read, const TbList *answers,
                                                   bool equal, void *opaque) {
    RankedStreamReply *reply = opaque;
    if (!equal) return CETTA_RANKED_READY_V1;
    TbStore *s = &read->observation.ctx->S;
    CettaRankedStatusV1 status = ranked_offer(read, tb_result_field(s, answers->items[0], 2, 1),
                                              conversion_steps, reply->receive, reply->receiver);
    *reply->equal = status == CETTA_RANKED_READY_V1;
    return status;
}

static CettaRankedStatusV1 ranked_conversion_stream(const CettaRankedNamedViewV1 *view,
    const char *sort, CettaRankedTermV1 left, CettaRankedTermV1 right, uint64_t work,
    CettaRankedStreamReceiveV1 receive, void *receiver, bool *equal, uint64_t *work_used) {
    if (equal) *equal = false;
    if (work_used) *work_used = 0;
    if (!equal || !work_used || !view || !view->port || !receive) return CETTA_RANKED_WRONG_LAYOUT_V1;
    RankedStreamReply reply = {.receive = receive, .receiver = receiver, .equal = equal};
    return ranked_run(&view->storage, view->port, sort, left, right, work, ranked_conversion_offer,
                      &reply, work_used);
}
#endif

static const CettaRankedConversionProviderV1 conversion_provider = {1u, observe_conversion};

__attribute__((visibility("default")))
const CettaRankedConversionProviderV1 *cetta_ranked_conversion_v1(void) { return &conversion_provider; }
