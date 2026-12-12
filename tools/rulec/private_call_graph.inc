/* Discover canonical call keys in first-discovery order. The mark arrays
 * index the existing term handles. Node marks become the DAG's roots
 * once all menus have closed. */
typedef enum { GRAPH_READY, GRAPH_PENDING, GRAPH_UNAVAILABLE, GRAPH_INVALID, GRAPH_STALE } GraphStatus;
typedef void *(*GraphResize)(void *, size_t);

typedef struct {
    bool *bits;
    uint32_t capacity;
} GraphMarks;

typedef struct {
    uint8_t *relative;
    uint32_t capacity;
    uint32_t next;
} GraphScopes;

typedef struct {
    TbList vertices;
    GraphMarks nodes, symbols;
    GraphScopes scopes;
    GraphResize resize;
} GraphBuilder;

typedef struct {
    GraphBuilder builder;
    FILE *stream;
    uint32_t written;
} GraphWriter;

static void *graph_reserve(GraphResize resize, void *memory, uint32_t *capacity,
                            uint32_t required, size_t width) {
    size_t max_count = SIZE_MAX / width;
    if (required > max_count) return NULL;
    uint64_t grown = *capacity ? *capacity : 8u;
    while (grown < required) grown *= 2u;
    if (grown > UINT32_MAX || grown > max_count) grown = required;
    void *result = resize(memory, (size_t)grown * width);
    if (!result) return NULL;
    memset((unsigned char *)result + (size_t)*capacity * width, 0, (size_t)(grown - *capacity) * width);
    *capacity = (uint32_t)grown;
    return result;
}

static bool graph_mark_room(GraphBuilder *builder, GraphMarks *marks, uint32_t required) {
    if (required <= marks->capacity) return true;
    bool *bits = graph_reserve(builder->resize, marks->bits, &marks->capacity, required, sizeof *bits);
    if (!bits) return false;
    marks->bits = bits;
    return true;
}

static bool graph_vertex(const TbStore *store, TbTerm term) {
    return TB_IS_NODE(term) ? term < store->nnodes : TB_IS_SYM(term) && TB_SYM_VAL(term) < store->syms.len;
}

static GraphStatus graph_discover(GraphBuilder *builder, const TbStore *store, TbTerm key) {
    if (!graph_vertex(store, key)) return GRAPH_INVALID;
    const bool node = TB_IS_NODE(key);
    uint32_t index = node ? key : TB_SYM_VAL(key);
    GraphMarks *marks = node ? &builder->nodes : &builder->symbols;
    if (!graph_mark_room(builder, marks, index + 1u)) return GRAPH_UNAVAILABLE;
    if (marks->bits[index]) return GRAPH_READY;

    TbList *vertices = &builder->vertices;
    if (vertices->len == vertices->cap) {
        if (vertices->len == UINT32_MAX) return GRAPH_UNAVAILABLE;
        TbTerm *items = graph_reserve(builder->resize, vertices->items, &vertices->cap,
                                      vertices->len + 1u, sizeof *items);
        if (!items) return GRAPH_UNAVAILABLE;
        vertices->items = items;
    }
    vertices->items[vertices->len++] = key;
    marks->bits[index] = true;
    return GRAPH_READY;
}

static TbTerm graph_entry(pc_Ctx *ctx, TbTerm sort, TbTerm subject) {
#if PC_CALL_SUMMARY
    TbList keys = pc_fn_ask_must_seed(ctx, sort, subject);
    TbTerm entry = !ctx->S.exhausted && keys.len == 1 ? keys.items[0] : TB_NONE;
    tb_list_free(&keys);
    return entry;
#else
    (void)ctx;
    (void)sort;
    return subject;
#endif
}

#if PC_CALL_SUMMARY
static bool graph_read_menu(pc_Ctx *ctx, bool *value, TbList *next) {
    *value = false;
    uint32_t count = 0;
    for (uint32_t i = 0; !ctx->S.exhausted && i < next->len; ++i) {
        TbTerm reply = next->items[i];
        if (!tb_has_results(&ctx->S, reply, 2)) return false;
        TbTerm directive = tb_result_field(&ctx->S, reply, 2, 0);
        TbTerm item = tb_result_field(&ctx->S, reply, 2, 1);
        if (item == TB_NONE || !TB_IS_SYM(directive) || TB_SYM_VAL(directive) >= ctx->S.syms.len) return false;
        const char *kind = ctx->S.syms.names[TB_SYM_VAL(directive)];
        if (!strcmp(kind, "PcAccept")) *value = true;
        else if (!strcmp(kind, "PcNeed")) next->items[count++] = item;
        else return false;
    }
    next->len = count;
    return !ctx->S.exhausted && !(*value && count);
}
#endif

static bool graph_menu(pc_Ctx *ctx, TbTerm sort, TbTerm here, bool *value, TbList *next) {
#if PC_CALL_SUMMARY
    (void)sort;
#if PC_LINKS_TAKES_DEPTH
    *next = pc_fn_ask_must_links(ctx, TB_INT(0), here);
#else
    *next = pc_fn_ask_must_links(ctx, here);
#endif
    return graph_read_menu(ctx, value, next);
#else
    bool step;
    if (!root_decision(ctx, sort, here, value, &step)) return false;
    if (!step) return true;
    *next = pc_fn_ask_guest_step(ctx, here);
    for (uint32_t i = 0; !ctx->S.exhausted && i < next->len; ++i) {
        TbTerm reply = next->items[i];
        if (!tb_has_results(&ctx->S, reply, 2)) return false;
        next->items[i] = tb_result_field(&ctx->S, reply, 2, 0);
        if (next->items[i] == TB_NONE) return false;
    }
    return !ctx->S.exhausted && next->len;
#endif
}

#if PC_CALL_SUMMARY && PC_SCOPED_INPUT && defined(pc_TAG_PcCallScope_1) && defined(pc_TAG_PcCallOpen_3)
/* A closed term can still use an offset relative to its enclosing call.
 * Record this property in allocation order. Every child has an older id. */
static GraphStatus graph_scope_removable(const TbStore *store, GraphBuilder *builder,
                                          TbTerm term, bool *removable) {
    *removable = false;
    if (!term || (TB_IS_NODE(term) && term >= store->nnodes)) return GRAPH_INVALID;
    if (!tb_is_closed(store, term)) return GRAPH_READY;
    if (!TB_IS_NODE(term)) {
        *removable = true;
        return GRAPH_READY;
    }
    GraphScopes *scopes = &builder->scopes;
    if (term >= scopes->capacity) {
        uint8_t *relative = graph_reserve(builder->resize, scopes->relative, &scopes->capacity,
                                          term + 1u, sizeof *relative);
        if (!relative) return GRAPH_UNAVAILABLE;
        scopes->relative = relative;
    }
    if (!scopes->next) scopes->next = 1u;
    for (; scopes->next <= term; ++scopes->next) {
        uint32_t index = scopes->next;
        const TbNode *node = &store->nodes[index];
        bool relative = node->tag == pc_TAG_PcAmbient_1;
        const TbTerm *children = tb_kids(store, node);
        for (uint8_t i = 0; i < node->arity && !relative; ++i) {
            TbTerm child = children[i];
            if (!TB_IS_NODE(child)) continue;
            if (child >= index) return GRAPH_INVALID;
            relative = scopes->relative[child];
        }
        scopes->relative[index] = relative;
    }
    *removable = !scopes->relative[term];
    return GRAPH_READY;
}
#endif

/* Only the graph's keys lose vacuous binders. Private returns retain
 * their binding structure for use in the caller. */
static GraphStatus graph_key(TbStore *store, GraphBuilder *builder, TbTerm key, TbTerm *out) {
    if (!graph_vertex(store, key)) return GRAPH_INVALID;
    *out = key;
#if PC_CALL_SUMMARY && PC_SCOPED_INPUT && defined(pc_TAG_PcCallScope_1) && defined(pc_TAG_PcCallOpen_3)
    while (tb_has_tag_arity(store, key, pc_TAG_PcCallScope_1, 1u)) {
        TbTerm binder = tb_kid(store, key, 0u);
        if (!graph_vertex(store, binder) || !tb_has_tag_arity(store, binder, TB_TAG_LAM, 1u))
            return GRAPH_INVALID;
        TbTerm inner = tb_kid(store, binder, 0u);
        if (!graph_vertex(store, inner)) return GRAPH_INVALID;
        bool removable;
        GraphStatus status = graph_scope_removable(store, builder, inner, &removable);
        if (status != GRAPH_READY || !removable) return status;
        *out = key = inner;
    }
    if (tb_has_tag_arity(store, key, pc_TAG_PcCallOpen_3, 3u)) {
        TbTerm binder = tb_kid(store, key, 2u);
        if (!graph_vertex(store, binder) || !tb_has_tag_arity(store, binder, TB_TAG_LAM, 1u))
            return GRAPH_INVALID;
        TbTerm body = tb_kid(store, binder, 0u);
        bool removable;
        GraphStatus status = graph_scope_removable(store, builder, body, &removable);
        if (status != GRAPH_READY || !removable) return status;
        TbTerm fields[] = {tb_kid(store, key, 0u), tb_kid(store, key, 1u), body};
        *out = tb_try_intern(store, pc_TAG_PcCallEntry_3, 3u, 0u, 0u, fields);
        if (!*out) return GRAPH_UNAVAILABLE;
    }
#else
    (void)builder;
#endif
    return GRAPH_READY;
}

static GraphStatus graph_begin(GraphWriter *writer, const TbStore *store, TbTerm origin) {
    GraphStatus status = graph_discover(&writer->builder, store, origin);
    if (status != GRAPH_READY) return status;
    return fprintf(writer->stream, "[\"closed\",%" PRIu32 ",[", origin) < 0
        ? GRAPH_UNAVAILABLE : GRAPH_READY;
}

static inline GraphStatus graph_append(GraphWriter *writer, TbStore *store, TbTerm here,
                                       bool value, const TbList *links) {
    GraphBuilder *builder = &writer->builder;
    /* A work cut happens between settled menus. A storage error can
     * interrupt serialization here, in which case the owner discards it. */
    FILE *out = writer->stream;
    if (writer->written) fputc(',', out);
    fprintf(out, "[%" PRIu32 ",", here);
    if (TB_IS_SYM(here)) write_string(out, store->syms.names[TB_SYM_VAL(here)]);
    else fprintf(out, "%" PRIu32, here);
    fprintf(out, ",%s,[", value ? "true" : "false");
    for (uint32_t i = 0; i < links->len; ++i) {
        TbTerm next;
        GraphStatus status = graph_key(store, builder, links->items[i], &next);
        if (status == GRAPH_READY) status = graph_discover(builder, store, next);
        if (status != GRAPH_READY) return status;
        if (i) fputc(',', out);
        fprintf(out, "%" PRIu32, next);
    }
    fputs("]]", out);
    if (ferror(out)) return GRAPH_UNAVAILABLE;
    ++writer->written;
    return GRAPH_READY;
}

static inline GraphStatus graph_end(GraphWriter *writer, const TbStore *store) {
    FILE *out = writer->stream;
    GraphBuilder *builder = &writer->builder;
    if (!graph_mark_room(builder, &builder->nodes, store->nnodes)) return GRAPH_UNAVAILABLE;
    fputs("],", out);
    if (!write_dag(out, store, builder->nodes.bits, false))
        return ferror(out) ? GRAPH_UNAVAILABLE : GRAPH_INVALID;
    return fprintf(out, ",%" PRIu64 "]", store->work_used) < 0 ? GRAPH_UNAVAILABLE : GRAPH_READY;
}

static void graph_builder_free(GraphBuilder *builder) {
    free(builder->scopes.relative);
    free(builder->nodes.bits);
    free(builder->symbols.bits);
    tb_list_free(&builder->vertices);
}

static GraphStatus write_call_graph(FILE *out, pc_Ctx *ctx, TbTerm sort, TbTerm subject, GraphResize resize) {
    TbTerm origin = graph_entry(ctx, sort, subject);
    if (ctx->S.exhausted) return GRAPH_PENDING;
    GraphWriter writer = {.builder.resize = resize, .stream = out};
    GraphStatus status = graph_begin(&writer, &ctx->S, origin);
    while (status == GRAPH_READY && writer.written < writer.builder.vertices.len) {
        TbTerm here = writer.builder.vertices.items[writer.written];
        bool value;
        TbList links = {0};
        if (graph_menu(ctx, sort, here, &value, &links))
            status = graph_append(&writer, &ctx->S, here, value, &links);
        else status = ctx->S.exhausted ? GRAPH_PENDING : GRAPH_INVALID;
        tb_list_free(&links);
    }
    if (status == GRAPH_READY) status = graph_end(&writer, &ctx->S);
    graph_builder_free(&writer.builder);
    return status;
}

#if PC_RETAINED_MUST
/* The writer is the result accumulated from settled tables. The current
 * table and its isolated guest probe own the future work. They share the
 * term arena and meter, while each owns its queue and scoped frames. */
typedef struct {
    GraphWriter writer;
    RetainedCalls calls;
    TbTerm sort, subject;
    char *result;
    size_t result_size;
    GraphStatus status;
} RetainedGraph;

static inline void retained_graph_init(RetainedGraph *run, Observation *owner,
                                       TbTerm sort, TbTerm subject, GraphResize resize) {
    *run = (RetainedGraph){.writer.builder.resize = resize,
        .sort = sort, .subject = subject, .status = GRAPH_PENDING};
    retained_calls_init(&run->calls, owner);
}

static inline GraphStatus graph_call_status(TbCallRunStatus status) {
    switch (status) {
    case TB_CALL_RUN_DONE: return GRAPH_READY;
    case TB_CALL_RUN_PENDING: return GRAPH_PENDING;
    case TB_CALL_RUN_UNAVAILABLE:
    case TB_CALL_RUN_STORAGE: return GRAPH_UNAVAILABLE;
    case TB_CALL_RUN_STALE: return GRAPH_STALE;
    case TB_CALL_RUN_INVALID: return GRAPH_INVALID;
    }
    return GRAPH_INVALID;
}

static inline GraphStatus retained_graph_requests(RetainedGraph *run, pc_Ctx *ctx) {
    GraphWriter *writer = &run->writer;
    TbCallRun *table = &run->calls.table;
    TbList *keys = &writer->builder.vertices;
    for (;;) {
        bool seed = !keys->len;
        if (!seed && writer->written == keys->len) {
            if (!tb_call_run_current(table)) return graph_call_status(table->failure);
            return graph_end(writer, &ctx->S);
        }
        TbTerm here = seed ? run->subject : keys->items[writer->written];
        if (!table->root) {
            bool started;
            if (seed) started = pc_start_ask_must_seed(ctx, table, run->sort, here);
#if PC_LINKS_TAKES_DEPTH
            else started = pc_start_ask_must_links(ctx, table, TB_INT(0), here);
#else
            else started = pc_start_ask_must_links(ctx, table, here);
#endif
            if (!started) return table->failure ? graph_call_status(table->failure) : GRAPH_INVALID;
        }
        TbList answers;
        GraphStatus status = graph_call_status(retained_calls_take(&run->calls, &answers));
        if (status == GRAPH_READY) {
            if (seed) status = answers.len == 1u ? graph_begin(writer, &ctx->S, answers.items[0]) : GRAPH_INVALID;
            else {
                bool value;
                status = graph_read_menu(ctx, &value, &answers)
                    ? graph_append(writer, &ctx->S, here, value, &answers) : GRAPH_INVALID;
            }
        }
        tb_list_free(&answers);
        if (status != GRAPH_READY) return status;
    }
}

/* A nonzero slice can spend exactly its allowance or finish with work left.
 * The raw meter also records the denied attempt. Keep the paid count across
 * slices and let the saved frame retry only that denied operation. */
static inline GraphStatus retained_graph_advance(RetainedGraph *run, uint64_t more) {
    if (run->status != GRAPH_PENDING || !more) return run->status;
    RetainedCalls *calls = &run->calls;
    if (!run->writer.stream) {
        run->writer.stream = open_memstream(&run->result, &run->result_size);
        if (!run->writer.stream) return run->status = GRAPH_UNAVAILABLE;
    }
    run->status = graph_call_status(retained_calls_open_slice(calls, more));
    if (run->status == GRAPH_READY) {
        run->status = retained_graph_requests(run, calls->owner->ctx);
        retained_calls_close_slice(calls);
        if (run->status == GRAPH_PENDING && calls->clamped) run->status = GRAPH_UNAVAILABLE;
    }
    if (run->status != GRAPH_PENDING) {
        if (fclose(run->writer.stream) && run->status == GRAPH_READY) run->status = GRAPH_UNAVAILABLE;
        run->writer.stream = NULL;
        if (run->status != GRAPH_READY) {
            free(run->result);
            run->result = NULL;
            run->result_size = 0u;
        }
    }
    return run->status;
}

static inline void retained_graph_free(RetainedGraph *run) {
    retained_calls_free(&run->calls);
    graph_builder_free(&run->writer.builder);
    if (run->writer.stream) fclose(run->writer.stream);
    free(run->result);
    *run = (RetainedGraph){0};
}
#endif

static int graph_terminal_report(GraphStatus status, uint64_t paid, bool source,
                                 char **response, size_t *size) {
    char report[128];
    switch (status) {
    case GRAPH_PENDING:
        snprintf(report, sizeof report, "[\"pending\",%" PRIu64 "]", paid);
        return literal_report(report, response, size);
    case GRAPH_UNAVAILABLE:
        snprintf(report, sizeof report, "[\"unavailable\",%" PRIu64 ",\"call graph %s\"]",
                 paid, source ? "source" : "storage");
        return literal_report(report, response, size);
    case GRAPH_STALE:
        snprintf(report, sizeof report, "[\"stale\",%" PRIu64 ",\"call graph source\"]", paid);
        return literal_report(report, response, size);
    case GRAPH_READY:
    case GRAPH_INVALID:
        return literal_report("[\"refused\",\"the native call graph has an invalid key or menu\"]", response, size);
    }
    return 0;
}

static inline int observe_call_graph(pc_Ctx *ctx, TbTerm sort, TbTerm subject, GraphResize resize,
                                     char **response, size_t *size) {
    uint64_t allowance = ctx->S.work_limit;
    if (!allowance) return literal_report("[\"pending\",0]", response, size);
    *response = NULL;
    *size = 0;
    FILE *graph = open_memstream(response, size);
    GraphStatus status = GRAPH_UNAVAILABLE;
    if (graph) {
        status = write_call_graph(graph, ctx, sort, subject, resize);
        if (fclose(graph) && status == GRAPH_READY) status = GRAPH_UNAVAILABLE;
    }
    if (status == GRAPH_READY) return 1;
    free(*response);
    *response = NULL;
    *size = 0;
    return graph_terminal_report(status, status == GRAPH_PENDING ? allowance : ctx->S.work_used,
                                 false, response, size);
}
