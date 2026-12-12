/* The installed compiler and the parsed input have the same owning
 * lifetime on either retained query. Only the publication state varies. */
typedef struct {
    pc_Ctx ctx;
    Observation observation;
    bool ordered;
    union {
#if PC_RETAINED_MUST
        RetainedGraph graph;
#endif
#if PC_RETAINED_ORDERED
        RetainedOrder answers;
#endif
    } query;
} PrivateExecution;

static void close_private_execution(void *owner) {
    PrivateExecution *run = owner;
#if PC_RETAINED_MUST
    if (!run->ordered) retained_graph_free(&run->query.graph);
#endif
#if PC_RETAINED_ORDERED
    if (run->ordered) retained_order_free(&run->query.answers);
#endif
    observation_free(&run->observation);
    free(run);
}

static TbTerm private_execution_subject(TbStore *store, uint32_t sort, const char *const *args,
                                        const size_t *lengths, size_t count, size_t at) {
    const TbMap *declared = NULL;
#if PC_SCOPED_INPUT
    TbMap names = {0};
    if (lengths[at] == 5u && !memcmp(args[at], "using", 5u)) {
        if (!read_free_declarations(store, &names, args, lengths, count, &at)) {
            tb_map_free(&names);
            return TB_NONE;
        }
        declared = &names;
    }
#endif
    TbTerm subject = read_subject(store, sort, args + at, lengths + at, count - at, declared);
#if PC_SCOPED_INPUT
    tb_map_free(&names);
#endif
    return subject;
}

static CettaSourceExecutionStatusV1 start_private_execution(const char *operation,
        const char *const *args, const size_t *lengths, size_t count, void **owner) {
    *owner = NULL;
    bool graph = PC_RETAINED_MUST && !strcmp(operation, "observe-private-must-graph");
    bool ordered = PC_RETAINED_ORDERED && !strcmp(operation, "observe-private-calls-ordered");
    size_t subject_at = ordered ? 2u : 1u;
    if ((!graph && !ordered) || count <= subject_at) return CETTA_SOURCE_DECLINED_V1;
    uint64_t sort, quota = UINT64_MAX;
    if (!natural(args[0], lengths[0], &sort) || sort >= sort_count) return CETTA_SOURCE_DECLINED_V1;
    if (ordered && (lengths[1] != 3u || memcmp(args[1], "all", 3u)) &&
        !natural(args[1], lengths[1], &quota)) return CETTA_SOURCE_DECLINED_V1;

    PrivateExecution *run = calloc(1u, sizeof *run);
    if (!run) return CETTA_SOURCE_UNAVAILABLE_V1;
    run->ordered = ordered;
    pc_init(&run->ctx, 64u);
    run->observation.ctx = &run->ctx;
    run->ctx.host_ud = &run->observation;
    run->ctx.rel_closed_miss = closed_miss;
    pc_bind_read_closed_miss(&run->ctx, tb_pinned_read_stamp);
    TbTerm subject = private_execution_subject(&run->ctx.S, (uint32_t)sort, args, lengths, count, subject_at);
    if (!subject) {
        close_private_execution(run);
        return CETTA_SOURCE_DECLINED_V1;
    }
    char name[32];
    snprintf(name, sizeof name, "PcSort%" PRIu64, sort);
    TbTerm at_sort = tb_sym_intern(&run->ctx.S, name);
#if PC_RETAINED_MUST
    if (graph) retained_graph_init(&run->query.graph, &run->observation, at_sort, subject, realloc);
#endif
#if PC_RETAINED_ORDERED
    if (ordered) retained_order_init(&run->query.answers, &run->observation, at_sort, subject, quota);
#endif
    *owner = run;
    return CETTA_SOURCE_PAUSED_V1;
}

static CettaSourceExecutionStatusV1 advance_private_execution(void *owner, uint64_t allowance,
        uint64_t *used, char **response, size_t *size) {
    PrivateExecution *run = owner;
    *response = NULL;
    *size = 0;
#if PC_RETAINED_ORDERED
    if (run->ordered) return retained_order_step(&run->query.answers, allowance, used, response, size);
#endif
#if PC_RETAINED_MUST
    RetainedGraph *graph = &run->query.graph;
    uint64_t before = graph->calls.paid;
    GraphStatus status = retained_graph_advance(graph, allowance);
    *used = graph->calls.paid - before;
    if (status == GRAPH_PENDING) return CETTA_SOURCE_PAUSED_V1;
    if (status == GRAPH_READY) {
        *response = graph->result;
        *size = graph->result_size;
        graph->result = NULL;
        graph->result_size = 0;
        return CETTA_SOURCE_DONE_V1;
    }
    return graph_terminal_report(status, graph->calls.paid, retained_source_unavailable(&graph->calls), response, size)
        ? CETTA_SOURCE_DONE_V1 : CETTA_SOURCE_UNAVAILABLE_V1;
#else
    *used = 0;
    return CETTA_SOURCE_DECLINED_V1;
#endif
}

static const CettaSourceCallExecutionV1 private_execution = {
    1u, start_private_execution, advance_private_execution, close_private_execution, free
};

__attribute__((visibility("default")))
const CettaSourceCallExecutionV1 *cetta_source_call_execution_v1(void) { return &private_execution; }
