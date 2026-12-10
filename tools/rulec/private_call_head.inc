/* Head evidence follows the recorded forward firings. Constructor frames
 * supply the application-spine depth; the host checks the actual redex. */

#if PC_NAMED_SPINE
static bool ranked_function_frame(RankedRead *read, TbTerm stage, const Constructor *ctor) {
    TbStore *terms = &read->observation.ctx->S;
    const char *name = symbol(terms, stage);
    for (size_t i = 0; name && i < named_visit_count; ++i) {
        if (!tb_work_tick(terms)) return false;
        const CettaGsltReferenceVisit *visit = &named_visits[i];
        if (strcmp(visit->stage, name)) continue;
        if (&constructors[visit->constructor] == ctor && !strcmp(ctor->ports[visit->port], "function"))
            return true;
        break;
    }
    read->wrong_layout = true;
    return false;
}
#endif

static bool head_depth(RankedRead *read, TbTerm frames, size_t *depth) {
    TbStore *terms = &read->observation.ctx->S;
    TbTerm halt = tb_sym_intern(terms, "PcHeadHalt");
    *depth = 0;
#if defined(pc_TAG_PcHeadFrame_2) && defined(pc_TAG_PcCallFrame_2)
    while (frames != halt) {
        if (!tb_work_tick(terms) || !tb_has_tag_arity(terms, frames, pc_TAG_PcHeadFrame_2, 2))
            return false;
        TbTerm frame = tb_kid(terms, frames, 0);
        if (!tb_has_tag_arity(terms, frame, pc_TAG_PcCallFrame_2, 2)) return false;
        const Constructor *ctor = ranked_packed_constructor(terms, tb_kid(terms, frame, 1));
        if (!ctor || (strcmp(ctor->source_name, "App") && strcmp(ctor->source_name, "TypeApp")))
            return false;
#if PC_NAMED_SPINE
        if (read->port && !ranked_function_frame(read, tb_kid(terms, frame, 0), ctor)) return false;
#endif
        ++*depth;
        frames = tb_kid(terms, frames, 1);
    }
#endif
    return frames == halt;
}

static bool head_step(RankedRead *read, TbTerm trace, CettaRankedHeadStepV1 *step, TbTerm *tail) {
    TbStore *terms = &read->observation.ctx->S;
    if (tb_has_tag_arity(terms, trace, pc_TAG_PcHeadFire_5, 5)) {
        const Constructor *ctor = ranked_packed_constructor(terms, tb_kid(terms, trace, 0));
        if (!ctor) return false;
        if (!strcmp(ctor->source_name, "App")) step->rule = CETTA_RANKED_HEAD_BETA_V1;
        else if (!strcmp(ctor->source_name, "TypeApp")) step->rule = CETTA_RANKED_HEAD_TYPE_BETA_V1;
        else return false;
        *tail = tb_kid(terms, trace, 4);
        return head_depth(read, tb_kid(terms, trace, 3), &step->spine_depth);
    }
    if (tb_has_tag_arity(terms, trace, pc_TAG_PcDefinitionUse_7, 7)) {
        TbTerm head = tb_kid(terms, trace, 2);
        const Constructor *ctor = ranked_packed_constructor(terms, head);
        if (!ctor || ctor->arity != 1 || strcmp(ctor->source_name, "Named")) return false;
        step->rule = CETTA_RANKED_HEAD_UNFOLD_V1;
        *tail = tb_kid(terms, trace, 6);
        return ranked_name_id(read, tb_kid(terms, head, 0), &step->name) &&
            ranked_number(terms, tb_kid(terms, trace, 3), &step->rank) &&
            head_depth(read, tb_kid(terms, trace, 5), &step->spine_depth);
    }
    return false;
}

static bool head_steps(RankedRead *read, TbTerm trace, RankedSink *sink) {
    TbStore *terms = &read->observation.ctx->S;
    TbTerm end = tb_sym_intern(terms, "PcEnd");
    TbTerm *pending = NULL;
    size_t length = 0, pending_cap = 0;
    while (trace != end || length) {
        if (!tb_work_tick(terms) ||
            (read->view->interrupted && read->view->interrupted(read->view->context))) goto incomplete;
        if (trace == end) {
            trace = pending[--length];
        } else if (tb_has_tag_arity(terms, trace, pc_TAG_PcHeadSequence_2, 2)) {
            if (length == pending_cap) {
                TbTerm *grown = ranked_grow(pending, &pending_cap, length + 1, sizeof *pending);
                if (!grown) goto no_memory;
                pending = grown;
            }
            pending[length++] = tb_kid(terms, trace, 1);
            trace = tb_kid(terms, trace, 0);
        } else {
            CettaRankedHeadStepV1 step = {0};
            TbTerm tail;
            if (!head_step(read, trace, &step, &tail)) goto incomplete;
            if (!ranked_deliver(read, sink, (CettaRankedConversionStepV1){
                    .op = CETTA_RANKED_CONVERSION_HEAD_V1, .action.head.step = step})) goto incomplete;
            trace = tail;
        }
    }
    free(pending);
    return true;
no_memory:
    read->allocation_failed = true;
incomplete:
    free(pending);
    return false;
}

typedef CettaRankedStatusV1 (*RankedHeadResult)(RankedRead *, TbTerm, void *);

static CettaRankedStatusV1 ranked_head_run(const CettaRankedViewV1 *view,
    CettaRankedPortLookupV1 port, const char *sort,
    CettaRankedTermV1 source, uint64_t work, RankedHeadResult project,
    void *receiver, uint64_t *work_used) {
    if (!work_used) return CETTA_RANKED_WRONG_LAYOUT_V1;
    *work_used = 0;
    if (!view || !view->describe || !view->child || !view->definition || !sort)
        return CETTA_RANKED_WRONG_LAYOUT_V1;
    if (!work) return CETTA_RANKED_EXHAUSTED_V1;
    uint32_t index = ranked_sort(sort);
    if (index == sort_count) return CETTA_RANKED_WRONG_LAYOUT_V1;
    pc_Ctx ctx;
    RankedRead read;
    ranked_init(&read, &ctx, view, port, work);
    TbTerm selected = ranked_sort_term(&ctx.S, index);
    TbTerm term = ranked_object(&read, source, index, true);
    TbList answers = term ? pc_fn_ask_head_evidence(&ctx, selected, term) : (TbList){0};
    CettaRankedStatusV1 status = CETTA_RANKED_UNAVAILABLE_V1;
    if (!ctx.S.exhausted && !read.unavailable && !read.wrong_layout && !read.allocation_failed &&
        answers.len == 1 && !(view->interrupted && view->interrupted(view->context)))
        status = project(&read, answers.items[0], receiver);
    status = ranked_status(&read, status);
    *work_used = ctx.S.work_used > work ? work : ctx.S.work_used;
    tb_list_free(&answers);
    ranked_free(&read);
    return status;
}

typedef struct {
    CettaRankedHeadReceiveV1 receive;
    void *receiver;
} RankedHeadReply;

typedef struct {
    RankedRead *read;
    CettaRankedHeadStepV1 *steps;
    size_t count, capacity;
} RankedHeadArray;

static bool ranked_collect_head(void *opaque, CettaRankedConversionStepV1 step, uint64_t work) {
    (void)work;
    RankedHeadArray *array = opaque;
    if (array->count == array->capacity) {
        CettaRankedHeadStepV1 *grown = ranked_grow(array->steps, &array->capacity,
            array->count + 1, sizeof *array->steps);
        if (!grown) {
            array->read->allocation_failed = true;
            return false;
        }
        array->steps = grown;
    }
    array->steps[array->count++] = step.action.head.step;
    return true;
}

static CettaRankedStatusV1 ranked_head_array(RankedRead *read, TbTerm proof, void *opaque) {
    RankedHeadReply *reply = opaque;
    RankedHeadArray array = {.read = read};
    CettaRankedStatusV1 status = ranked_project(read, proof, head_steps, ranked_collect_head, &array);
    if (status == CETTA_RANKED_READY_V1 &&
        !reply->receive(reply->receiver, array.steps, array.count, read->observation.ctx->S.work_used))
        status = CETTA_RANKED_UNAVAILABLE_V1;
    free(array.steps);
    return status;
}

static CettaRankedStatusV1 ranked_head_observe_with(const CettaRankedViewV1 *view,
    CettaRankedPortLookupV1 port, const char *sort, CettaRankedTermV1 source, uint64_t work,
    CettaRankedHeadReceiveV1 receive, void *receiver, uint64_t *work_used) {
    if (work_used) *work_used = 0;
    if (!receive) return CETTA_RANKED_WRONG_LAYOUT_V1;
    RankedHeadReply reply = {receive, receiver};
    return ranked_head_run(view, port, sort, source, work, ranked_head_array, &reply, work_used);
}

static CettaRankedStatusV1 ranked_head_observe(const CettaRankedViewV1 *view, const char *sort,
    CettaRankedTermV1 source, uint64_t work, CettaRankedHeadReceiveV1 receive,
    void *receiver, uint64_t *work_used) {
    return ranked_head_observe_with(view, NULL, sort, source, work, receive, receiver, work_used);
}

#if PC_NAMED_SPINE
static CettaRankedStatusV1 ranked_head_named(const CettaRankedNamedViewV1 *view, const char *sort,
    CettaRankedTermV1 source, uint64_t work, CettaRankedHeadReceiveV1 receive,
    void *receiver, uint64_t *work_used) {
    if (work_used) *work_used = 0;
    if (!view || !view->port) return CETTA_RANKED_WRONG_LAYOUT_V1;
    return ranked_head_observe_with(&view->storage, view->port, sort, source, work, receive,
                                    receiver, work_used);
}

typedef struct {
    CettaRankedStreamReceiveV1 receive;
    void *receiver;
    bool *equal;
} RankedStreamReply;

static CettaRankedStatusV1 ranked_head_offer(RankedRead *read, TbTerm proof, void *opaque) {
    RankedStreamReply *reply = opaque;
    return ranked_offer(read, proof, head_steps, reply->receive, reply->receiver);
}

static CettaRankedStatusV1 ranked_head_stream(const CettaRankedNamedViewV1 *view, const char *sort,
    CettaRankedTermV1 source, uint64_t work, CettaRankedStreamReceiveV1 receive,
    void *receiver, uint64_t *work_used) {
    if (work_used) *work_used = 0;
    if (!view || !view->port || !receive) return CETTA_RANKED_WRONG_LAYOUT_V1;
    RankedStreamReply reply = {.receive = receive, .receiver = receiver};
    return ranked_head_run(&view->storage, view->port, sort, source, work,
                           ranked_head_offer, &reply, work_used);
}
#endif

static const CettaRankedHeadProviderV1 head_provider = {1u, ranked_head_observe};

__attribute__((visibility("default")))
const CettaRankedHeadProviderV1 *cetta_ranked_head_v1(void) { return &head_provider; }
