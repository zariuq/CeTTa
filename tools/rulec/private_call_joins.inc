/* Pull one reply at a time from the compiled plan. Each child input is a
 * captured part of the subject. A producer depends on those inputs in
 * proof order and remembers the prefix it has already supplied. */
#include "native/rule_components/rc_tcalc_miller.h"

typedef struct {
    uint32_t producer, reply;
} GuestInput;

typedef struct {
    TbTerm subject, owner, first_name, *additional_names, roster, plan, first_reply;
    TbList later_replies;
    GuestInput first_input, *additional_inputs;
    uint32_t names, input, ninputs, capacity;
    bool prepared, done, busy;
} GuestProducer;

typedef struct { uint32_t producer, reply; } GuestDemand;

struct GuestJoins {
    GuestProducer *producers;
    GuestDemand *stack;
    TbMap subjects;
    uint32_t length, capacity, depth, stack_capacity;
};

static void guest_joins_free(GuestJoins *joins) {
    if (!joins) return;
    for (uint32_t i = 0; i < joins->length; ++i) {
        GuestProducer *producer = &joins->producers[i];
        tb_list_free(&producer->later_replies);
        free(producer->additional_names);
        free(producer->additional_inputs);
    }
    tb_map_free(&joins->subjects);
    free(joins->producers);
    free(joins->stack);
    free(joins);
}

#if defined(pc_TAG_PcCallScope_1) || defined(pc_TAG_PcCallScope_2)
static OrderStatus guest_open_scope(TbStore *store, TbTerm key, GuestProducer *producer) {
    TbTerm binder = TB_NONE;
#ifdef pc_TAG_PcCallScope_1
    if (tb_has_tag_arity(store, key, pc_TAG_PcCallScope_1, 1u)) {
        producer->names = 1u;
        binder = tb_kid(store, key, 0u);
    }
#endif
#ifdef pc_TAG_PcCallScope_2
    if (tb_has_tag_arity(store, key, pc_TAG_PcCallScope_2, 2u)) {
        TbTerm count = tb_kid(store, key, 0u);
        if (!TB_IS_INT(count) || TB_INT_VAL(count) < 2) return ORDER_INVALID;
        producer->names = (uint32_t)TB_INT_VAL(count);
        binder = tb_kid(store, key, 1u);
    }
#endif
    if (!producer->names) return ORDER_WORK;
#if WORD_OPEN_NAMES
    if (!word_binding_shape(store, binder, producer->names)) return ORDER_INVALID;
    TbTerm *names = &producer->first_name;
    if (producer->names > 1u) {
        names = calloc(producer->names, sizeof(*names));
        if (!names) return ORDER_UNAVAILABLE;
        producer->additional_names = names;
    }
    return word_open_bindings(store, TB_NONE, key, binder, producer->names, &producer->owner,
                              names, &producer->subject);
#else
    (void)binder;
    return ORDER_INVALID;
#endif
}
#endif

/* These plans read no ambient assumptions. An abstraction is keyed while
 * closed, retaining any free names from the caller. Open its body once and
 * close both reply ports before sharing them with its readers. */
static OrderStatus guest_producer(GuestJoins *joins, TbStore *store, TbTerm key, uint32_t *id) {
    *id = tb_map_get(&joins->subjects, key);
    if (*id) return ORDER_WORK;
    if (joins->length == UINT32_MAX) return ORDER_UNAVAILABLE;
    GuestProducer producer = {.subject = key};
    if (joins->length == joins->capacity) {
        GuestProducer *grown = graph_reserve(realloc, joins->producers, &joins->capacity,
                                             joins->length + 1u, sizeof(*grown));
        if (!grown) return ORDER_UNAVAILABLE;
        joins->producers = grown;
    }
#if defined(pc_TAG_PcCallScope_1) || defined(pc_TAG_PcCallScope_2)
    OrderStatus opened = guest_open_scope(store, key, &producer);
    if (opened != ORDER_WORK) {
        free(producer.additional_names);
        return opened;
    }
#endif
    joins->producers[joins->length++] = producer;
    tb_map_put(&joins->subjects, key, joins->length);
    *id = joins->length;
    return ORDER_WORK;
}

static OrderStatus guest_demand(GuestJoins *joins, uint32_t producer, uint32_t reply) {
    if (joins->producers[producer - 1u].busy) return ORDER_INVALID;
    if (joins->depth == UINT32_MAX) return ORDER_UNAVAILABLE;
    if (joins->depth == joins->stack_capacity) {
        GuestDemand *grown = graph_reserve(realloc, joins->stack, &joins->stack_capacity,
                                           joins->depth + 1u, sizeof(*grown));
        if (!grown) return ORDER_UNAVAILABLE;
        joins->stack = grown;
    }
    joins->stack[joins->depth++] = (GuestDemand){producer, reply};
    joins->producers[producer - 1u].busy = true;
    return ORDER_WORK;
}

static inline GuestInput *guest_input(GuestProducer *producer, uint32_t index) {
    return index ? &producer->additional_inputs[index - 1u] : &producer->first_input;
}

static inline TbTerm guest_reply(const GuestProducer *producer, uint32_t index) {
    return index ? producer->later_replies.items[index - 1u] : producer->first_reply;
}

static inline uint32_t guest_reply_count(const GuestProducer *producer) {
    return producer->later_replies.len + (producer->first_reply != TB_NONE);
}

/* The last port is the tail of the spine. It is the only port in a
 * unary call, so that case needs neither a list cell nor a spill. */
static OrderStatus guest_prepare(GuestJoins *joins, TbStore *store, uint32_t id, TbTerm requests, TbTerm end) {
    uint32_t count = 0u;
    for (TbTerm at = requests; at != end;) {
        if (!graph_vertex(store, at) || count == UINT8_MAX) return ORDER_INVALID;
        TbTerm child = at;
#ifdef pc_TAG_PcJoinCons_2
        if (tb_has_tag_arity(store, at, pc_TAG_PcJoinCons_2, 2u)) {
            child = tb_kid(store, at, 0u);
            at = tb_kid(store, at, 1u);
            if (at == end || !graph_vertex(store, child)) return ORDER_INVALID;
        } else
#endif
            at = end;
        uint32_t child_id;
        OrderStatus registered = guest_producer(joins, store, child, &child_id);
        if (registered != ORDER_WORK) return registered;
        GuestProducer *producer = &joins->producers[id - 1u];
        if (count > producer->capacity) {
            GuestInput *grown = graph_reserve(realloc, producer->additional_inputs, &producer->capacity,
                                              count, sizeof(*grown));
            if (!grown) return ORDER_UNAVAILABLE;
            producer->additional_inputs = grown;
        }
        *guest_input(producer, count++) = (GuestInput){.producer = child_id};
    }
    GuestProducer *producer = &joins->producers[id - 1u];
    producer->ninputs = count;
    producer->input = 0u;
    producer->prepared = true;
    return ORDER_WORK;
}

static OrderStatus guest_tuple(const GuestJoins *joins, TbStore *store, GuestProducer *producer, TbTerm *tuple) {
    *tuple = TB_NONE;
    for (uint32_t i = producer->ninputs; i > 0u; --i) {
        const GuestInput *input = guest_input(producer, i - 1u);
        TbTerm reply = guest_reply(&joins->producers[input->producer - 1u], input->reply);
        if (!tb_has_results(store, reply, 2u)) return ORDER_INVALID;
        TbTerm fields[] = {tb_result_field(store, reply, 2u, 0u), tb_result_field(store, reply, 2u, 1u)};
        TbTerm item = word_intern(store, pc_TAG_PcJoinReply_2, 2u, fields);
        if (!item) return ORDER_UNAVAILABLE;
        if (!*tuple) *tuple = item;
        else {
#ifdef pc_TAG_PcJoinCons_2
            *tuple = word_intern(store, pc_TAG_PcJoinCons_2, 2u, (TbTerm[]){item,*tuple});
            if (!*tuple) return ORDER_UNAVAILABLE;
#else
            return ORDER_INVALID;
#endif
        }
    }
    return ORDER_WORK;
}

static OrderStatus guest_record(TbStore *store, GuestProducer *producer, TbTerm plan, TbTerm reply) {
    if (!graph_vertex(store, reply) || !tb_has_results(store, reply, 2u)) return ORDER_INVALID;
    TbTerm fields[] = {tb_result_field(store, reply, 2u, 0u), tb_result_field(store, reply, 2u, 1u)};
    uint64_t ordinal, proof;
    if (!graph_vertex(store, fields[0]) || !graph_vertex(store, fields[1]) ||
        !proof_ordinal(symbol(store, tb_kid(store, plan, 0u)), &ordinal) ||
        !proof_ordinal(term_label(store, fields[1]), &proof) || proof != ordinal)
        return ORDER_INVALID;
    if (producer->names) {
        const TbTerm *names = producer->additional_names ? producer->additional_names : &producer->first_name;
        for (size_t field = 0u; field < 2u; ++field) {
            fields[field] = tb_miller_close(store, fields[field], producer->names, names);
            if (!fields[field]) return ORDER_UNAVAILABLE;
            if (!tb_scope_returns(store, fields[field], producer->owner)) return ORDER_INVALID;
        }
        reply = tb_try_intern(store, TB_TAG_AP_DYN, 2u, TB_NF_RESULTS, 0u, fields);
        if (!reply) return ORDER_UNAVAILABLE;
    }
    if (!producer->first_reply) {
        producer->first_reply = reply;
        return ORDER_WORK;
    }
    TbList *replies = &producer->later_replies;
    if (replies->len == UINT32_MAX - 1u) return ORDER_UNAVAILABLE;
    if (replies->len == replies->cap) {
        TbTerm *grown = graph_reserve(realloc, replies->items, &replies->cap, replies->len + 1u, sizeof(*grown));
        if (!grown) return ORDER_UNAVAILABLE;
        replies->items = grown;
    }
    replies->items[replies->len++] = reply;
    return ORDER_WORK;
}

static inline void guest_next_plan(GuestProducer *producer) {
    producer->plan = TB_NONE;
    producer->prepared = false;
}

static OrderStatus guest_plan(pc_Ctx *ctx, GuestProducer *producer, TbTerm end) {
    TbStore *store = &ctx->S;
    if (!producer->roster) {
        if (!tb_work_can_enter(store)) return ORDER_WORK;
        TbTerm roster = pc_fn_ask_guest_roster(ctx, producer->subject);
        if (store->exhausted) return ORDER_WORK;
        if (roster && graph_vertex(store, roster) && tb_has_tag_arity(store, roster, pc_TAG_PcJoinPlan_3, 3u)) {
            producer->plan = roster;
            producer->roster = end;
            return ORDER_WORK;
        }
        producer->roster = roster ? roster : end;
    }
    if (producer->roster == end) {
        producer->done = true;
        return ORDER_WORK;
    }
#if PC_JOIN_MULTI
    if (!graph_vertex(store, producer->roster) ||
        !tb_has_tag_arity(store, producer->roster, pc_TAG_PcArms_2, 2u)) return ORDER_INVALID;
    if (!tb_work_can_enter(store)) return ORDER_WORK;
    TbTerm selector = tb_kid(store, producer->roster, 0u);
    TbTerm plan = pc_fn_ask_guest_plan(ctx, selector, producer->subject);
    if (store->exhausted) return ORDER_WORK;
    producer->roster = tb_kid(store, producer->roster, 1u);
    if (plan) {
        if (!graph_vertex(store, plan) || !tb_has_tag_arity(store, plan, pc_TAG_PcJoinPlan_3, 3u) ||
            tb_kid(store, plan, 0u) != selector) return ORDER_INVALID;
        producer->plan = plan;
    }
    return ORDER_WORK;
#else
    return ORDER_INVALID;
#endif
}

/* Demand one certified reply. The leftmost input is the outer loop.
 * An unfinished earlier input remains on the stack across a work cut. */
static OrderStatus guest_pull(GuestJoins *joins, pc_Ctx *ctx, uint32_t id, uint32_t index,
                              TbTerm end, TbTerm *reply, bool *done) {
    TbStore *store = &ctx->S;
    *reply = TB_NONE;
    *done = false;
    if (!joins->depth) {
        OrderStatus pushed = guest_demand(joins, id, index);
        if (pushed != ORDER_WORK) return pushed;
    } else if (joins->stack[0].producer != id || joins->stack[0].reply != index) return ORDER_INVALID;
    for (;;) {
        GuestDemand demand = joins->stack[joins->depth - 1u];
        GuestProducer *p = &joins->producers[demand.producer - 1u];
        if (demand.reply < guest_reply_count(p) || p->done) {
            p->busy = false;
            if (--joins->depth) continue;
            if (index < guest_reply_count(p)) *reply = guest_reply(p, index);
            else *done = true;
            return ORDER_WORK;
        }
        if (!p->plan) {
            OrderStatus status = guest_plan(ctx, p, end);
            if (status != ORDER_WORK || store->exhausted) return status;
            continue;
        }
        TbTerm plan = p->plan;
        TbTerm requests = tb_kid(store, plan, 1u);
        TbTerm task = tb_kid(store, plan, 2u);
        if (requests == end) {
#ifdef pc_TAG_PcJoinDone_2
            if (!graph_vertex(store, task) || !tb_has_tag_arity(store, task, pc_TAG_PcJoinDone_2, 2u))
                return ORDER_INVALID;
            TbTerm fields[] = {tb_kid(store, task, 0u),tb_kid(store, task, 1u)};
            TbTerm ready = tb_try_intern(store, TB_TAG_AP_DYN, 2u, TB_NF_RESULTS, 0u, fields);
            if (!ready) return ORDER_UNAVAILABLE;
            OrderStatus status = guest_record(store, p, plan, ready);
            if (status != ORDER_WORK) return status;
            guest_next_plan(p);
            continue;
#else
            return ORDER_INVALID;
#endif
        }
        if (!p->prepared) {
            OrderStatus status = guest_prepare(joins, store, demand.producer, requests, end);
            if (status != ORDER_WORK) return status;
            continue;
        }
        if (p->input < p->ninputs) {
            GuestInput *input = guest_input(p, p->input);
            const GuestProducer *child = &joins->producers[input->producer - 1u];
            if (input->reply < guest_reply_count(child)) ++p->input;
            else if (!child->done) {
                OrderStatus pushed = guest_demand(joins, input->producer, input->reply);
                if (pushed != ORDER_WORK) return pushed;
            } else if (!p->input || !child->first_reply) guest_next_plan(p);
            else {
                input->reply = 0u;
                ++guest_input(p, --p->input)->reply;
            }
            continue;
        }
        if (!tb_work_can_enter(store)) return ORDER_WORK;
        TbTerm tuple;
        OrderStatus status = guest_tuple(joins, store, p, &tuple);
        if (status != ORDER_WORK) return status;
        TbTerm checked = pc_fn_ask_guest_fill(ctx, task, tuple);
        if (store->exhausted) return ORDER_WORK;
        if (checked) {
            status = guest_record(store, p, plan, checked);
            if (status != ORDER_WORK) return status;
        }
        ++guest_input(p, --p->input)->reply;
    }
}
