typedef struct {
    CettaRankedStreamStepV1 receive;
    void *receiver;
    bool declined;
} RankedSink;

typedef bool (*RankedProofWalk)(RankedRead *, TbTerm, RankedSink *);

static bool ranked_deliver(RankedRead *read, RankedSink *sink, CettaRankedConversionStepV1 step) {
    if (sink->receive && !sink->declined)
        sink->declined = !sink->receive(sink->receiver, step, read->observation.ctx->S.work_used);
    return !read->allocation_failed;
}

static CettaRankedStatusV1 ranked_project(RankedRead *read, TbTerm proof, RankedProofWalk walk,
                                          CettaRankedStreamStepV1 receive, void *receiver) {
    RankedSink sink = {.receive = receive, .receiver = receiver};
    const CettaRankedViewV1 *view = read->view;
    bool complete = walk(read, proof, &sink) &&
        !(view->interrupted && view->interrupted(view->context));
    return ranked_status(read, complete ? CETTA_RANKED_READY_V1 : CETTA_RANKED_UNAVAILABLE_V1);
}

#if PC_NAMED_SPINE
typedef struct {
    RankedRead *read;
    TbTerm proof;
    RankedProofWalk walk;
    bool visited;
    CettaRankedStatusV1 status;
} RankedStream;

static CettaRankedStatusV1 ranked_visit(void *opaque, CettaRankedStreamStepV1 receive,
                                        void *receiver, uint64_t *work_used) {
    RankedStream *state = opaque;
    TbStore *terms = &state->read->observation.ctx->S;
    if (state->visited || !work_used) {
        state->visited = true;
        state->status = CETTA_RANKED_WRONG_LAYOUT_V1;
        return state->status;
    }
    state->visited = true;
    state->status = ranked_project(state->read, state->proof, state->walk, receive, receiver);
    *work_used = terms->work_used > terms->work_limit ? terms->work_limit : terms->work_used;
    return state->status;
}

static CettaRankedStatusV1 ranked_offer(RankedRead *read, TbTerm proof, RankedProofWalk walk,
                                        CettaRankedStreamReceiveV1 receive, void *receiver) {
    RankedStream state = {.read = read, .proof = proof, .walk = walk,
                          .status = CETTA_RANKED_UNAVAILABLE_V1};
    const CettaRankedStreamV1 stream = {&state, read->observation.ctx->S.work_used, ranked_visit};
    bool accepted = receive(receiver, &stream);
    if (!accepted && state.status == CETTA_RANKED_READY_V1) return CETTA_RANKED_UNAVAILABLE_V1;
    return state.status;
}
#endif
