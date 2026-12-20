/* The generated caller borrows a typed input view from its host. The
 * constructor layout and scope rules come from the compiled presentation. */
#include "native/ranked_comparison_provider_v1.h"

typedef struct {
    Observation observation;
    const CettaRankedViewV1 *view;
    CettaRankedPortLookupV1 port;
    TbMap names, entries;
    uint8_t *port_slots;
    bool unavailable, wrong_layout, allocation_failed;
} RankedRead;

typedef struct {
    CettaRankedTermV1 source;
    const Constructor *ctor;
    const uint8_t *slots;
    size_t base;
    uint32_t binder_sort;
    unsigned next;
} RankedInputFrame;

static void *ranked_grow(void *old, size_t *capacity, size_t needed, size_t item_size) {
    size_t next = *capacity ? *capacity : 16;
    while (next < needed) {
        if (next > SIZE_MAX / 2) return NULL;
        next *= 2;
    }
    if (next > SIZE_MAX / item_size) return NULL;
    void *result = realloc(old, next * item_size);
    if (result) *capacity = next;
    return result;
}

static const Constructor *ranked_constructor(const CettaRankedNodeV1 *node, uint32_t sort) {
    const Constructor *result = NULL;
    size_t length = strlen(node->label);
    for (size_t i = 0; i < constructor_count; ++i) {
        const Constructor *ctor = &constructors[i];
        if (ctor->sort != sort || ctor->arity != node->arity || ctor->source_length != length ||
            memcmp(ctor->source_name, node->label, length)) continue;
        if (result) return NULL;
        result = ctor;
    }
    return result;
}

/* Cache each reached constructor's bijection. The first byte marks a
 * completed map, followed by host slots in authored field order. */
static bool ranked_slots(RankedRead *read, const Constructor *ctor, const uint8_t **slots) {
    *slots = NULL;
    if (!read->port || !ctor->arity) return true;
#if PC_NAMED_PORTS
    if (!read->port_slots) {
        read->port_slots = calloc(named_slot_count, sizeof *read->port_slots);
        if (!read->port_slots) {
            read->allocation_failed = true;
            return false;
        }
    }
    uint8_t *mapping = read->port_slots + ctor->port_offset;
    if (!mapping[0]) {
        bool seen[UINT8_MAX + 1u] = {0};
        for (size_t i = 0; i < ctor->arity; ++i) {
            if (!tb_work_tick(&read->observation.ctx->S)) return false;
            if (read->view->interrupted && read->view->interrupted(read->view->context)) {
                read->unavailable = true;
                return false;
            }
            const Field *field = &ctor->fields[i];
            const char *binder = field->binder_sort == UINT32_MAX ? NULL : source_sorts[field->binder_sort];
            CettaRankedPortV1 host = {0};
            if (!read->port(read->view->context, source_sorts[ctor->sort], ctor->source_name,
                            ctor->ports[i], &host) || host.slot >= ctor->arity || seen[host.slot] ||
                !host.sort || strcmp(host.sort, source_sorts[field->sort]) ||
                ((binder == NULL) != (host.binder_sort == NULL)) ||
                (binder && strcmp(binder, host.binder_sort))) {
                read->wrong_layout = true;
                return false;
            }
            seen[host.slot] = true;
            mapping[i + 1] = (uint8_t)host.slot;
        }
        mapping[0] = 1u;
    }
    *slots = mapping + 1;
    return true;
#else
    read->wrong_layout = true;
    return false;
#endif
}

static TbTerm ranked_bound(TbStore *terms, uint64_t index, const Field *field,
                           const RankedInputFrame *stack, size_t depth, bool ambient) {
    uint64_t distance = 0;
    uint32_t binder = field->binder_sort;
    for (;;) {
        if (binder != UINT32_MAX) {
            if (binder == field->sort) {
                if (!index) return distance <= TB_IMM_PAY ? TB_BVAR(distance) : TB_NONE;
                --index;
            }
            ++distance;
        }
        if (!depth) break;
        binder = stack[--depth].binder_sort;
    }
    if (!ambient || index > (UINT64_MAX - field->sort) / sort_count) return TB_NONE;
    /* A rigid address is distinct from a declaration name and from the
     * address of another sort. Local binders leave this address alone. */
    TbTerm address = intern_natural(terms, index * sort_count + field->sort);
    return address ? tb_mk1(terms, pc_TAG_PcAmbient_1, address) : TB_NONE;
}

static TbTerm ranked_leaf(RankedRead *read, const CettaRankedNodeV1 *node, const Field *field,
                          const RankedInputFrame *stack, size_t depth, bool ambient) {
    TbStore *terms = &read->observation.ctx->S;
    if (node->shape == CETTA_RANKED_BOUND_V1)
        return ranked_bound(terms, node->ordinal, field, stack, depth, ambient);
    if (node->shape == CETTA_RANKED_NAME_V1) {
        TbTerm spelling = intern_free_name(terms, node->label, node->length);
        if (spelling == TB_NONE) return TB_NONE;
        TbTerm ordinal = intern_natural(terms, node->ordinal);
        TbTerm previous = tb_map_get(&read->names, spelling);
        if (previous != TB_NONE && previous != ordinal) return TB_NONE;
        tb_map_put(&read->names, spelling, ordinal);
        return tb_mk1(terms, pc_TAG_PcFree_1, spelling);
    }
    if (node->shape == CETTA_RANKED_INDEX_V1) {
        char text[32];
        int length = snprintf(text, sizeof text, "%" PRIu64, node->ordinal);
        TbTerm spelling = intern_free_name(terms, text, (size_t)length);
        return spelling ? tb_mk1(terms, pc_TAG_PcFree_1, spelling) : TB_NONE;
    }
    return TB_NONE;
}

static TbTerm ranked_object(RankedRead *read, CettaRankedTermV1 source, uint32_t sort, bool ambient) {
    TbStore *terms = &read->observation.ctx->S;
    const CettaRankedViewV1 *view = read->view;
    RankedInputFrame *stack = NULL;
    TbTerm *children = NULL, result = TB_NONE;
    size_t depth = 0, used = 0, stack_capacity = 0, child_capacity = 0;
    const Field root = {sort, UINT32_MAX};
    const Field *field = &root;
    while (tb_work_tick(terms)) {
        if (view->interrupted && view->interrupted(view->context)) {
            read->unavailable = true;
            goto done;
        }
        CettaRankedNodeV1 node = {0};
        if (!view->describe(view->context, source, &node)) {
            read->unavailable = true;
            goto done;
        }
        if (!node.sort || strcmp(node.sort, source_sorts[field->sort])) goto incompatible;
        TbTerm term;
        if (node.shape == CETTA_RANKED_CONSTRUCTOR_V1) {
            const Constructor *ctor = node.label ? ranked_constructor(&node, field->sort) : NULL;
            if (!ctor) goto incompatible;
            if (ctor->arity) {
                const uint8_t *slots;
                if (!ranked_slots(read, ctor, &slots)) goto done;
                if (depth == stack_capacity) {
                    RankedInputFrame *grown = ranked_grow(stack, &stack_capacity, depth + 1, sizeof *stack);
                    if (!grown) goto no_memory;
                    stack = grown;
                }
                if (ctor->arity > SIZE_MAX - used) goto no_memory;
                if (used + ctor->arity > child_capacity) {
                    TbTerm *grown = ranked_grow(children, &child_capacity, used + ctor->arity, sizeof *children);
                    if (!grown) goto no_memory;
                    children = grown;
                }
                stack[depth++] = (RankedInputFrame){source, ctor, slots, used, field->binder_sort, 0};
                used += ctor->arity;
                field = &ctor->fields[0];
                if (!view->child(view->context, source, slots ? slots[0] : 0, &source)) goto incompatible;
                continue;
            }
            term = tb_sym_intern(terms, ctor->name);
        } else {
            if (node.arity) goto incompatible;
            term = ranked_leaf(read, &node, field, stack, depth, ambient);
        }
        uint32_t binder = field->binder_sort;
        for (;;) {
            if (!term) goto incompatible;
            if (binder != UINT32_MAX) term = tb_mk_lam(terms, term);
            if (!term) goto incompatible;
            if (!depth) {
                if (!tb_is_closed(terms, term)) goto incompatible;
                result = term;
                goto done;
            }
            RankedInputFrame *parent = &stack[depth - 1];
            children[parent->base + parent->next++] = term;
            if (parent->next < parent->ctor->arity) {
                field = &parent->ctor->fields[parent->next];
                size_t slot = parent->slots ? parent->slots[parent->next] : parent->next;
                if (!view->child(view->context, parent->source, slot, &source))
                    goto incompatible;
                break;
            }
            term = tb_intern(terms, parent->ctor->tag, parent->ctor->arity, 0, 0,
                             children + parent->base);
            used = parent->base;
            binder = parent->binder_sort;
            --depth;
        }
    }
    goto done;
incompatible:
    read->wrong_layout = true;
    goto done;
no_memory:
    read->allocation_failed = true;
done:
    free(stack);
    free(children);
    return result;
}

static const Constructor *ranked_packed_constructor(const TbStore *terms, TbTerm term) {
    if (!TB_IS_NODE(term)) return NULL;
    uint16_t tag = terms->nodes[term].tag;
    for (size_t i = 0; i < constructor_count; ++i)
        if (constructors[i].arity && constructors[i].tag == tag) return &constructors[i];
    return NULL;
}

static bool ranked_number(TbStore *terms, TbTerm term, uint64_t *number) {
    return TB_IS_SYM(term) &&
        natural(terms->syms.names[TB_SYM_VAL(term)], tb_sym_len(terms, term), number);
}

static bool ranked_name_id(RankedRead *read, TbTerm name, uint64_t *id) {
    TbStore *terms = &read->observation.ctx->S;
    if (!tb_has_tag_arity(terms, name, pc_TAG_PcFree_1, 1)) return false;
    return ranked_number(terms, tb_map_get(&read->names, tb_kid(terms, name, 0)), id);
}

static TbTerm ranked_waiting_entry(void *data, TbTerm key) {
    RankedRead *read = data;
    TbTerm existing = tb_map_get(&read->entries, key);
    if (existing) return existing;
    TbStore *terms = &read->observation.ctx->S;
    if (!tb_work_tick(terms)) return TB_NONE;
    if (read->view->interrupted && read->view->interrupted(read->view->context)) goto unavailable;
    if (!tb_has_tag_arity(terms, key, pc_TAG_PcWaiting_2, 2)) goto unavailable;
    TbTerm head = tb_kid(terms, key, 1);
    const Constructor *ctor = ranked_packed_constructor(terms, head);
    if (!ctor || ctor->arity != 1) goto unavailable;
    char sort[32];
    snprintf(sort, sizeof sort, "PcSort%u", ctor->sort);
    if (tb_kid(terms, key, 0) != tb_sym_intern(terms, sort)) goto unavailable;
    uint64_t ordinal, rank;
    if (!ranked_name_id(read, tb_kid(terms, head, 0), &ordinal)) goto unavailable;
    CettaRankedTermV1 body;
    CettaRankedLookupV1 found = read->view->definition(read->view->context, ctor->source_name,
        ctor->source_length, ordinal, &rank, &body);
    TbTerm value;
    if (found == CETTA_RANKED_FOLDED_V1) value = tb_sym_intern(terms, "PcFolded");
    else if (found == CETTA_RANKED_FOUND_V1) {
        TbTerm projected = ranked_object(read, body, ctor->sort, false);
        if (!projected) return TB_NONE;
        value = tb_mk2(terms, pc_TAG_PcFound_2, intern_natural(terms, rank), projected);
    } else goto unavailable;
    if (value) tb_map_put(&read->entries, key, value);
    return value;
unavailable:
    read->unavailable = true;
    return TB_NONE;
}

static void ranked_init(RankedRead *read, pc_Ctx *ctx, const CettaRankedViewV1 *view,
                        CettaRankedPortLookupV1 port, uint64_t work) {
    pc_init(ctx, 64);
    *read = (RankedRead){.observation = {.ctx = ctx}, .view = view, .port = port};
    ctx->host_ud = &read->observation;
    ctx->rel_closed_miss = closed_miss;
    ctx->rel_natural_before = natural_before;
    ctx->rel_waiting_entries = ranked_waiting_entry;
    ctx->S.work_limit = work;
}

static void ranked_free(RankedRead *read) {
    free(read->port_slots);
    tb_map_free(&read->entries);
    tb_map_free(&read->names);
    observation_free(&read->observation);
}

static uint32_t ranked_sort(const char *sort) {
    uint32_t index = 0;
    while (index < sort_count && strcmp(source_sorts[index], sort)) ++index;
    return index;
}

static TbTerm ranked_sort_term(TbStore *terms, uint32_t sort) {
    char name[32];
    snprintf(name, sizeof name, "PcSort%u", sort);
    return tb_sym_intern(terms, name);
}

typedef CettaRankedStatusV1 (*RankedResult)(RankedRead *, const TbList *, bool, void *);

static CettaRankedStatusV1 ranked_status(RankedRead *read, CettaRankedStatusV1 status) {
    if (read->observation.ctx->S.exhausted) return CETTA_RANKED_EXHAUSTED_V1;
    if (read->wrong_layout) return CETTA_RANKED_WRONG_LAYOUT_V1;
    if (read->allocation_failed) return CETTA_RANKED_RESOURCE_V1;
    return status;
}

static CettaRankedStatusV1 ranked_run(const CettaRankedViewV1 *view, CettaRankedPortLookupV1 port,
    const char *sort,
    CettaRankedTermV1 left, CettaRankedTermV1 right, uint64_t work, RankedResult result,
    void *receiver, uint64_t *work_used) {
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
    TbTerm a = ranked_object(&read, left, index, true);
    TbTerm b = a ? ranked_object(&read, right, index, true) : TB_NONE;
    TbList answers = {0};
    if (a && b) {
#if PC_COMPARE_TAKES_DEPTH
        answers = pc_fn_ask_compare_observe(&ctx, TB_INT(0), selected, a, b);
#else
        answers = pc_fn_ask_compare_observe(&ctx, selected, a, b);
#endif
    }
    CettaRankedStatusV1 status = CETTA_RANKED_UNAVAILABLE_V1;
    if (!ctx.S.exhausted && !read.unavailable && !read.wrong_layout && !read.allocation_failed &&
        answers.len == 1 && !(view->interrupted && view->interrupted(view->context))) {
        TbTerm answer = answers.items[0];
        if (tb_has_results(&ctx.S, answer, 2)) {
            TbTerm bit = tb_result_field(&ctx.S, answer, 2, 0);
            bool yes = bit == tb_sym_intern(&ctx.S, "Yes");
            if (yes || bit == tb_sym_intern(&ctx.S, "No"))
                status = result(&read, &answers, yes, receiver);
        }
    }
    status = ranked_status(&read, status);
    *work_used = ctx.S.work_used > work ? work : ctx.S.work_used;
    tb_list_free(&answers);
    ranked_free(&read);
    return status;
}

typedef struct {
    bool include_trace;
    CettaRankedObservationV1 *observation;
} RankedJson;

static CettaRankedStatusV1 ranked_json(RankedRead *read, const TbList *answers, bool equal, void *data) {
    RankedJson *json = data;
    CettaRankedObservationV1 *result = json->observation;
    if (json->include_trace) {
        TbStore *terms = &read->observation.ctx->S;
        FILE *out = open_memstream(&result->trace, &result->length);
        if (!out) return CETTA_RANKED_RESOURCE_V1;
        bool complete = write_report(out, terms, answers, terms->work_limit, 2, false, "ready", NULL);
        if (fclose(out) || !complete) {
            free(result->trace);
            *result = (CettaRankedObservationV1){0};
            return CETTA_RANKED_RESOURCE_V1;
        }
    }
    result->equal = equal;
    return CETTA_RANKED_READY_V1;
}

static CettaRankedStatusV1 ranked_observe_measured(const CettaRankedViewV1 *view, const char *sort,
    CettaRankedTermV1 left, CettaRankedTermV1 right, uint64_t work, bool include_trace,
    CettaRankedObservationV2 *measured) {
    *measured = (CettaRankedObservationV2){0};
    RankedJson json = {include_trace, &measured->observation};
    return ranked_run(view, NULL, sort, left, right, work, ranked_json, &json, &measured->work_used);
}

#if PC_NAMED_PORTS
static CettaRankedStatusV1 ranked_compare_named(const CettaRankedNamedViewV1 *view, const char *sort,
    CettaRankedTermV1 left, CettaRankedTermV1 right, uint64_t work, bool include_trace,
    CettaRankedObservationV2 *measured) {
    if (!measured) return CETTA_RANKED_WRONG_LAYOUT_V1;
    *measured = (CettaRankedObservationV2){0};
    if (!view || !view->port) return CETTA_RANKED_WRONG_LAYOUT_V1;
    RankedJson json = {include_trace, &measured->observation};
    return ranked_run(&view->storage, view->port, sort, left, right, work, ranked_json, &json,
                      &measured->work_used);
}
#endif

static CettaRankedStatusV1 ranked_observe(const CettaRankedViewV1 *view, const char *sort,
    CettaRankedTermV1 left, CettaRankedTermV1 right, uint64_t work, CettaRankedObservationV1 *result) {
    CettaRankedObservationV2 measured;
    CettaRankedStatusV1 status = ranked_observe_measured(view, sort, left, right, work, true, &measured);
    *result = measured.observation;
    return status;
}

static const CettaRankedComparisonProviderV1 ranked_provider = {1u, ranked_observe, free};
static const CettaRankedComparisonProviderV2 measured_provider = {2u, ranked_observe_measured, free};

__attribute__((visibility("default")))
const CettaRankedComparisonProviderV1 *cetta_ranked_comparison_v1(void) {
    return &ranked_provider;
}

__attribute__((visibility("default")))
const CettaRankedComparisonProviderV2 *cetta_ranked_comparison_v2(void) {
    return &measured_provider;
}

#if PC_HEAD_EVIDENCE
#include "private_call_stream.inc"
#include "private_call_head.inc"
#if defined(pc_TAG_PcCmpField_2) && defined(pc_TAG_PcCmpSpine_2)
#include "private_call_conversion.inc"
#endif
#endif

#if PC_NAMED_PORTS
static const CettaRankedNamedProviderV1 named_provider = {
    .abi_version = 1u, .compare = ranked_compare_named, .release = free,
#if PC_NAMED_SPINE
    .head = ranked_head_named,
#if defined(pc_TAG_PcCmpField_2) && defined(pc_TAG_PcCmpSpine_2)
    .conversion = ranked_conversion_named,
#endif
#endif
};

__attribute__((visibility("default")))
const CettaRankedNamedProviderV1 *cetta_ranked_named_v1(void) { return &named_provider; }
#endif

#if PC_NAMED_SPINE
static const CettaRankedStreamProviderV1 stream_provider = {
    .abi_version = 1u, .head = ranked_head_stream,
#if defined(pc_TAG_PcCmpField_2) && defined(pc_TAG_PcCmpSpine_2)
    .conversion = ranked_conversion_stream,
#endif
};

__attribute__((visibility("default")))
const CettaRankedStreamProviderV1 *cetta_ranked_stream_v1(void) { return &stream_provider; }
#endif
