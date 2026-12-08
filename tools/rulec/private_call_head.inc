/* Head evidence follows the recorded forward firings. Constructor frames
 * supply the application-spine depth; the host checks the actual redex. */

static bool head_depth(TbStore *terms, TbTerm frames, size_t *depth) {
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
        return head_depth(terms, tb_kid(terms, trace, 3), &step->spine_depth);
    }
    if (tb_has_tag_arity(terms, trace, pc_TAG_PcDefinitionUse_7, 7)) {
        TbTerm head = tb_kid(terms, trace, 2);
        const Constructor *ctor = ranked_packed_constructor(terms, head);
        if (!ctor || ctor->arity != 1 || strcmp(ctor->source_name, "Named")) return false;
        step->rule = CETTA_RANKED_HEAD_UNFOLD_V1;
        *tail = tb_kid(terms, trace, 6);
        return ranked_name_id(read, tb_kid(terms, head, 0), &step->name) &&
            ranked_number(terms, tb_kid(terms, trace, 3), &step->rank) &&
            head_depth(terms, tb_kid(terms, trace, 5), &step->spine_depth);
    }
    return false;
}

static bool head_steps(RankedRead *read, TbTerm trace, CettaRankedHeadStepV1 **out, size_t *count) {
    TbStore *terms = &read->observation.ctx->S;
    TbTerm end = tb_sym_intern(terms, "PcEnd");
    TbTerm *pending = NULL;
    size_t length = 0, pending_cap = 0, step_cap = 0;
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
            if (*count == step_cap) {
                CettaRankedHeadStepV1 *grown = ranked_grow(*out, &step_cap, *count + 1, sizeof **out);
                if (!grown) goto no_memory;
                *out = grown;
            }
            (*out)[(*count)++] = step;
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

static CettaRankedStatusV1 ranked_head_observe(const CettaRankedViewV1 *view, const char *sort,
    CettaRankedTermV1 source, uint64_t work, CettaRankedHeadReceiveV1 receive,
    void *receiver, uint64_t *work_used) {
    *work_used = 0;
    if (!view || !view->describe || !view->child || !view->definition || !sort || !receive)
        return CETTA_RANKED_WRONG_LAYOUT_V1;
    if (!work) return CETTA_RANKED_EXHAUSTED_V1;
    uint32_t index = ranked_sort(sort);
    if (index == sort_count) return CETTA_RANKED_WRONG_LAYOUT_V1;
    pc_Ctx ctx;
    RankedRead read;
    ranked_init(&read, &ctx, view, work);
    TbTerm selected = ranked_sort_term(&ctx.S, index);
    TbTerm term = ranked_object(&read, source, index, true);
    TbList answers = term ? pc_fn_ask_head_evidence(&ctx, selected, term) : (TbList){0};
    CettaRankedHeadStepV1 *steps = NULL;
    size_t count = 0;
    bool complete = !ctx.S.exhausted && !read.unavailable && answers.len == 1 &&
                    head_steps(&read, answers.items[0], &steps, &count);
    *work_used = ctx.S.work_used > work ? work : ctx.S.work_used;
    CettaRankedStatusV1 status = CETTA_RANKED_UNAVAILABLE_V1;
    if (ctx.S.exhausted) status = CETTA_RANKED_EXHAUSTED_V1;
    else if (read.wrong_layout) status = CETTA_RANKED_WRONG_LAYOUT_V1;
    else if (read.allocation_failed) status = CETTA_RANKED_RESOURCE_V1;
    else if (complete && !(view->interrupted && view->interrupted(view->context)) &&
             receive(receiver, steps, count, *work_used))
        status = CETTA_RANKED_READY_V1;
    free(steps);
    tb_list_free(&answers);
    ranked_free(&read);
    return status;
}

static const CettaRankedHeadProviderV1 head_provider = {1u, ranked_head_observe};

__attribute__((visibility("default")))
const CettaRankedHeadProviderV1 *cetta_ranked_head_v1(void) { return &head_provider; }
