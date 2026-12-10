/* The generated word controller owns the next instruction. An unopened
 * root keeps its address until it has a hit. A residual producer then
 * occupies the next possible child address. */
#if PC_ORDERED_ARMS && defined(pc_TAG_PcArms_2) && (defined(pc_TAG_PcTryArms_5) || defined(pc_TAG_PcTryProbe_5))
#define WORD_ARM_PLAN 1
#else
#define WORD_ARM_PLAN 0
#endif
#if WORD_ARM_PLAN && PC_ORDERED_PROBE && defined(pc_TAG_PcTryProbe_5)
#define WORD_PROBE_PLAN 1
#else
#define WORD_PROBE_PLAN 0
#endif
#if PC_SCOPED_INPUT && defined(pc_TAG_fv_1) && defined(pc_TAG_lv_1)
#define WORD_OPEN_NAMES 1
#else
#define WORD_OPEN_NAMES 0
#endif
#if WORD_OPEN_NAMES && defined(pc_TAG_PcCallOpen_3) && defined(pc_TAG_PcCallEntry_3)
#define WORD_SCOPED_FRAME 1
#else
#define WORD_SCOPED_FRAME 0
#endif

#if PC_ORDERED_JOIN
typedef struct GuestJoins GuestJoins;
#endif

typedef struct {
    TbTerm key, history;
    uint32_t frame, address, menu;
} WordJob;

typedef struct {
    WordJob *items;
    uint32_t length, capacity, head;
} WordQueue;

typedef struct {
    uint32_t previous, slot;
} WordAddress;

typedef struct {
    TbTerm caller, port, before;
    uint32_t previous;
#if WORD_SCOPED_FRAME
    TbTerm owner, name;
#endif
} WordFrame;

typedef struct {
    WordJob parent;
    TbTerm offer, arms;
    TbList ready;
    const TbList *probe;
    uint32_t head, next_slot, next_free;
    bool queued;
#if PC_ORDERED_JOIN
    uint32_t producer;
#endif
} WordMenu;

typedef enum { WORD_SEED, WORD_OFFER, WORD_MENU, WORD_PROBE, WORD_ARM, WORD_RESUME, WORD_JOIN } WordPhase;

typedef struct {
    WordQueue current, later;
    WordAddress *addresses;
    WordFrame *frames;
    WordMenu *menus;
    uint32_t address_count, address_capacity, frame_count, frame_capacity, depth;
    uint32_t menu_count, menu_capacity, active_menu, free_menu;
    TbTerm offer, returned, inside, end, done;
    HistoryKind *kinds;
    ProofComparison *comparison;
    uint32_t indexed, kinds_capacity, comparison_capacity;
    WordPhase phase;
    bool started;
#if PC_ORDERED_JOIN
    GuestJoins *joins;
#endif
} WordFrontier;

static bool word_queue_reserve(WordQueue *queue, uint32_t extra) {
    if (extra > UINT32_MAX - queue->length) return false;
    uint32_t length = queue->length + extra;
    if (length <= queue->capacity) return true;
    WordJob *items = graph_reserve(realloc, queue->items, &queue->capacity, length, sizeof(*items));
    if (!items) return false;
    queue->items = items;
    return true;
}

static TbTerm word_intern(TbStore *store, uint16_t tag, uint8_t arity, const TbTerm *fields) {
    return tb_try_intern(store, tag, arity, 0u, 0u, fields);
}

#if WORD_OPEN_NAMES && (WORD_SCOPED_FRAME || (PC_ORDERED_JOIN && \
    (defined(pc_TAG_PcCallScope_1) || defined(pc_TAG_PcCallScope_2))))
static inline bool word_binding_shape(const TbStore *store, TbTerm binder, uint32_t count) {
    if (!graph_vertex(store, binder) || !tb_is_closed(store, binder)) return false;
    for (uint32_t i = 0u; i < count; ++i) {
        if (!tb_has_tag_arity(store, binder, TB_TAG_LAM, 1u)) return false;
        binder = tb_kid(store, binder, 0u);
    }
    return true;
}

/* This owner belongs to lexical scope, independently of the address
 * used to schedule each occurrence. Emitted rule ordinals are ints. */
static inline OrderStatus word_open_bindings(TbStore *store, TbTerm enclosing, TbTerm key,
                                             TbTerm binder, uint32_t count, TbTerm *owner,
                                             TbTerm *names, TbTerm *body) {
    *owner = tb_scope_frame(store, enclosing, UINT32_MAX, 1u, &key);
    if (!*owner) return ORDER_UNAVAILABLE;
    for (uint32_t i = 0u; i < count; ++i) {
        TbTerm local = tb_scope_name(store, *owner, i);
        TbTerm level = local ? word_intern(store, pc_TAG_lv_1, 1u, &local) : TB_NONE;
        names[i] = level ? word_intern(store, pc_TAG_fv_1, 1u, &level) : TB_NONE;
        if (!names[i]) return ORDER_UNAVAILABLE;
        binder = tb_open1(store, tb_kid(store, binder, 0u), names[i]);
        if (!binder) return ORDER_UNAVAILABLE;
    }
    *body = binder;
    return ORDER_WORK;
}
#endif

#if PC_ORDERED_JOIN
#include "private_call_joins.inc"
#endif

static void word_frontier_free(WordFrontier *frontier) {
    free(frontier->current.items);
    free(frontier->later.items);
    free(frontier->addresses);
    free(frontier->frames);
    for (uint32_t i = 0; i < frontier->menu_count; ++i) tb_list_free(&frontier->menus[i].ready);
    free(frontier->menus);
    free(frontier->kinds);
    free(frontier->comparison);
#if PC_ORDERED_JOIN
    guest_joins_free(frontier->joins);
#endif
}

#if WORD_SCOPED_FRAME
static OrderStatus word_open_scope(TbStore *store, WordFrame *frame, TbTerm *child) {
    if (!tb_has_tag_arity(store, *child, pc_TAG_PcCallOpen_3, 3u)) return ORDER_WORK;
    TbTerm body, binder = tb_kid(store, *child, 2u);
    if (!word_binding_shape(store, binder, 1u)) return ORDER_INVALID;
    OrderStatus opened = word_open_bindings(store, frame->owner, *child, binder, 1u,
                                            &frame->owner, &frame->name, &body);
    if (opened != ORDER_WORK) return opened;
    TbTerm fields[] = {tb_kid(store, *child, 0u), tb_kid(store, *child, 1u), body};
    TbTerm entry = word_intern(store, pc_TAG_PcCallEntry_3, 3u, fields);
    if (!entry) return ORDER_UNAVAILABLE;
    *child = entry;
    return ORDER_WORK;
}
#endif

static bool word_address_room(WordFrontier *frontier, uint32_t count) {
    if (count > UINT32_MAX - frontier->address_count) return false;
    uint32_t needed = frontier->address_count + count;
    if (needed <= frontier->address_capacity) return true;
    WordAddress *addresses = graph_reserve(realloc, frontier->addresses, &frontier->address_capacity,
                                            needed, sizeof(*addresses));
    if (!addresses) return false;
    frontier->addresses = addresses;
    return true;
}

static uint32_t word_address(WordFrontier *frontier, uint32_t parent, uint32_t slot) {
    frontier->addresses[frontier->address_count++] = (WordAddress){parent, slot};
    return frontier->address_count;
}

static void word_retire_menu(WordFrontier *frontier, uint32_t id) {
    WordMenu *menu = &frontier->menus[id - 1u];
    tb_list_free(&menu->ready);
    *menu = (WordMenu){.next_free = frontier->free_menu};
    frontier->free_menu = id;
}

static inline bool word_menu_live(const WordMenu *menu) {
#if PC_ORDERED_JOIN
    if (menu->producer) return true;
#endif
    return menu->ready.len || menu->arms;
}

static OrderStatus word_consume(WordFrontier *frontier, WordJob *job) {
    if (job->menu) {
        WordMenu *menu = &frontier->menus[job->menu - 1u];
        if (word_menu_live(menu)) {
            if (!word_address_room(frontier, 1u)) return ORDER_UNAVAILABLE;
            *job = (WordJob){.address = word_address(frontier, menu->parent.address, menu->next_slot),
                             .menu = job->menu};
            return ORDER_WORK;
        }
        word_retire_menu(frontier, job->menu);
    }
    ++frontier->current.head;
    return ORDER_WORK;
}

/* A history spine is accumulated backwards. A completed child already
 * carries its own forward history, including each visited port. */
static OrderStatus word_history(TbStore *store, const WordFrontier *frontier, TbTerm reverse, TbTerm *out) {
    TbTerm history = frontier->end;
    while (reverse != frontier->end) {
        if (!TB_IS_NODE(reverse) || reverse >= store->nnodes) return ORDER_INVALID;
        const TbNode *node = &store->nodes[reverse];
        uint16_t tag = node->tag;
        uint8_t arity = node->arity;
        TbTerm fields[3];
        if (arity != 2u && arity != 3u) return ORDER_INVALID;
        const char *label = term_label(store, reverse);
        if ((arity == 2u && strcmp(label, "PcRoot")) || (arity == 3u && strcmp(label, "PcVisit")))
            return ORDER_INVALID;
        memcpy(fields, tb_kids(store, node), (size_t)arity * sizeof(*fields));
        reverse = fields[arity - 1u];
        fields[arity - 1u] = history;
        history = word_intern(store, tag, arity, fields);
        if (!history) return ORDER_UNAVAILABLE;
    }
    *out = history;
    return ORDER_WORK;
}

static int word_compare_root(const void *left, const void *right, void *data) {
    const ReplyOrder *order = data;
    return compare_proofs(order, tb_result_field(order->store, *(const TbTerm *)left, 2u, 1u),
                          tb_result_field(order->store, *(const TbTerm *)right, 2u, 1u));
}

static inline OrderStatus word_sort_menu(WordFrontier *frontier, const TbStore *store, TbList *menu) {
    uint32_t nodes = store->nnodes;
    if (nodes > frontier->kinds_capacity) {
        HistoryKind *kinds = graph_reserve(realloc, frontier->kinds, &frontier->kinds_capacity,
                                           nodes, sizeof(*kinds));
        if (!kinds) return ORDER_UNAVAILABLE;
        frontier->kinds = kinds;
    }
    if (frontier->indexed < nodes) {
        index_histories_from(store, frontier->kinds, frontier->indexed ? frontier->indexed : 1u);
        frontier->indexed = nodes;
    }
    for (uint32_t slot = 0; slot < menu->len; ++slot) {
        TbTerm answer = menu->items[slot];
        if (!tb_has_results(store, answer, 2u) ||
            !graph_vertex(store, tb_result_field(store, answer, 2u, 0u)) ||
            !valid_proof(store, frontier->kinds, tb_result_field(store, answer, 2u, 1u))) return ORDER_INVALID;
    }
    if (menu->len < 2u) return ORDER_WORK;
    if (nodes > frontier->comparison_capacity) {
        ProofComparison *stack = graph_reserve(realloc, frontier->comparison, &frontier->comparison_capacity,
                                                nodes, sizeof(*stack));
        if (!stack) return ORDER_UNAVAILABLE;
        frontier->comparison = stack;
    }
    ReplyOrder order = {.store = store, .stack = frontier->comparison};
    qsort_r(menu->items, menu->len, sizeof(*menu->items), word_compare_root, &order);
    for (uint32_t slot = 1u; slot < menu->len; ++slot)
        if (!word_compare_root(&menu->items[slot - 1u], &menu->items[slot], &order)) return ORDER_INVALID;
    return ORDER_WORK;
}

static inline OrderStatus word_read_menu(WordFrontier *frontier, const TbStore *store,
                                        const TbList *answers, TbList *menu) {
    size_t count = answers->len;
    if (!count) return ORDER_WORK;
    if (count > SIZE_MAX / sizeof(TbTerm)) return ORDER_UNAVAILABLE;
    menu->items = malloc(count * sizeof(*menu->items));
    if (!menu->items) return ORDER_UNAVAILABLE;
    menu->len = answers->len;
    memcpy(menu->items, answers->items, count * sizeof(*menu->items));
    return word_sort_menu(frontier, store, menu);
}

static inline OrderStatus word_child(TbStore *store, TbTerm offer, const WordJob *parent,
                                    TbTerm answer, uint32_t address, uint32_t menu, WordJob *out) {
#if defined(pc_TAG_PcRoot_2) && defined(pc_TAG_PcCallEntry_3)
    TbTerm mode = tb_kid(store, offer, 0u);
    TbTerm sort = tb_kid(store, offer, 1u);
    TbTerm target = tb_result_field(store, answer, 2u, 0u);
    TbTerm proof = tb_result_field(store, answer, 2u, 1u);
    TbTerm next = word_intern(store, pc_TAG_PcCallEntry_3, 3u, (TbTerm[]){mode, sort, target});
    TbTerm history = word_intern(store, pc_TAG_PcRoot_2, 2u, (TbTerm[]){proof, parent->history});
    if (!next || !history) return ORDER_UNAVAILABLE;
    *out = (WordJob){next, history, parent->frame, address, menu};
    return ORDER_WORK;
#else
    (void)store;
    (void)offer;
    (void)parent;
    (void)answer;
    (void)address;
    (void)menu;
    (void)out;
    return ORDER_INVALID;
#endif
}

static OrderStatus word_branch(WordFrontier *frontier, TbStore *store, WordJob *job, const TbList *answers) {
#if defined(pc_TAG_PcTry_4) && defined(pc_TAG_PcRoot_2)
    if (!answers->len) {
        job->key = tb_kid(store, frontier->offer, 3u);
        return ORDER_WORK;
    }
    if (frontier->depth == TB_IMM_PAY) return ORDER_DEPTH_LIMIT;
    if (!word_address_room(frontier, answers->len) ||
        !word_queue_reserve(&frontier->later, answers->len)) return ORDER_UNAVAILABLE;
    TbList menu = {0};
    OrderStatus status = word_read_menu(frontier, store, answers, &menu);
    if (status == ORDER_WORK) {
        for (uint32_t slot = 0; slot < menu.len; ++slot) {
            uint32_t address = word_address(frontier, job->address, slot);
            status = word_child(store, frontier->offer, job, menu.items[slot], address, 0u,
                                &frontier->later.items[frontier->later.length]);
            if (status != ORDER_WORK) break;
            ++frontier->later.length;
        }
    }
    tb_list_free(&menu);
    return status == ORDER_WORK ? word_consume(frontier, job) : status;
#else
    (void)frontier; (void)store; (void)job; (void)answers;
    return ORDER_INVALID;
#endif
}

#if WORD_ARM_PLAN || PC_ORDERED_JOIN
static WordMenu *word_new_menu(WordFrontier *frontier, const WordJob *job, TbTerm offer) {
    uint32_t id = frontier->free_menu;
    if (id) {
        frontier->free_menu = frontier->menus[id - 1u].next_free;
    } else {
        if (frontier->menu_count == UINT32_MAX) return NULL;
        if (frontier->menu_count == frontier->menu_capacity) {
            WordMenu *menus = graph_reserve(realloc, frontier->menus, &frontier->menu_capacity,
                                           frontier->menu_count + 1u, sizeof(*menus));
            if (!menus) return NULL;
            frontier->menus = menus;
        }
        id = ++frontier->menu_count;
    }
    WordJob parent = *job;
    parent.menu = 0u;
    frontier->menus[id - 1u] = (WordMenu){.parent = parent, .offer = offer};
    frontier->active_menu = id;
    return &frontier->menus[id - 1u];
}

static OrderStatus word_enqueue_menu(WordFrontier *frontier, WordJob *job, WordMenu *menu) {
    if (frontier->depth == TB_IMM_PAY) return ORDER_DEPTH_LIMIT;
    if (!word_address_room(frontier, 1u) || !word_queue_reserve(&frontier->later, 1u))
        return ORDER_UNAVAILABLE;
    frontier->later.items[frontier->later.length++] =
        (WordJob){.address = word_address(frontier, menu->parent.address, 0u), .menu = frontier->active_menu};
    menu->queued = true;
    frontier->phase = WORD_OFFER;
    return word_consume(frontier, job);
}
#endif

#if WORD_ARM_PLAN
static OrderStatus word_begin_arms(WordFrontier *frontier, TbStore *store, const WordJob *job,
                                   TbTerm offer, bool probe) {
    TbTerm arms = tb_kid(store, offer, 4u);
    if (arms == frontier->end) return ORDER_INVALID;
    bool first = true;
    uint64_t previous = 0;
    for (TbTerm at = arms; at != frontier->end; at = tb_kid(store, at, 1u)) {
        uint64_t ordinal;
        if (!graph_vertex(store, at) || !tb_has_tag_arity(store, at, pc_TAG_PcArms_2, 2u) ||
            !proof_ordinal(symbol(store, tb_kid(store, at, 0u)), &ordinal) ||
            (!first && ordinal <= previous)) return ORDER_INVALID;
        first = false;
        previous = ordinal;
    }
    WordMenu *menu = word_new_menu(frontier, job, offer);
    if (!menu) return ORDER_UNAVAILABLE;
    menu->arms = arms;
    frontier->phase = probe ? WORD_PROBE : WORD_ARM;
    return ORDER_WORK;
}

#if WORD_PROBE_PLAN
static OrderStatus word_probe_ready(WordFrontier *frontier, const TbStore *store, WordJob *job,
                                    const TbList *answers) {
    if (!answers->len) {
        frontier->phase = WORD_ARM;
        return ORDER_WORK;
    }
    TbTerm witness = answers->items[0];
    if (!tb_has_results(store, witness, 2u) ||
        !graph_vertex(store, tb_result_field(store, witness, 2u, 0u))) return ORDER_INVALID;
    uint64_t ordinal;
    if (!proof_ordinal(term_label(store, tb_result_field(store, witness, 2u, 1u)), &ordinal))
        return ORDER_INVALID;
    WordMenu *menu = &frontier->menus[frontier->active_menu - 1u];
    for (TbTerm at = menu->arms; at != frontier->end; at = tb_kid(store, at, 1u)) {
        uint64_t allowed;
        if (proof_ordinal(symbol(store, tb_kid(store, at, 0u)), &allowed) && allowed == ordinal) {
            menu->probe = answers;
            return word_enqueue_menu(frontier, job, menu);
        }
    }
    return ORDER_INVALID;
}

static TbTerm word_probe_answer(const TbStore *store, const WordMenu *menu) {
    if (!menu->probe) return TB_NONE;
    const char *selected = symbol(store, tb_kid(store, menu->arms, 0u));
    TbTerm found = TB_NONE;
    for (uint32_t i = 0; i < menu->probe->len; ++i) {
        TbTerm answer = menu->probe->items[i];
        if (!tb_has_results(store, answer, 2u)) return TB_NONE;
        TbTerm proof = tb_result_field(store, answer, 2u, 1u);
        if (strcmp(term_label(store, proof), selected)) continue;
        if (found) return TB_NONE;
        found = answer;
    }
    return found;
}

static bool word_has_peer(const WordFrontier *frontier, const WordJob *job) {
    if (frontier->current.length - frontier->current.head > 1u) return true;
    if (!job->menu) return false;
    const WordMenu *parent = &frontier->menus[job->menu - 1u];
    return word_menu_live(parent);
}
#endif

static OrderStatus word_arm_ready(WordFrontier *frontier, TbStore *store, WordJob *job, const TbList *answers) {
    WordMenu *menu = &frontier->menus[frontier->active_menu - 1u];
    TbTerm selected = tb_kid(store, menu->arms, 0u);
    TbTerm rest = tb_kid(store, menu->arms, 1u);
    menu->arms = rest == frontier->end ? TB_NONE : rest;
    OrderStatus status = word_read_menu(frontier, store, answers, &menu->ready);
    if (status != ORDER_WORK) return status;
    uint64_t ordinal;
    if (!proof_ordinal(symbol(store, selected), &ordinal)) return ORDER_INVALID;
    for (uint32_t i = 0; i < menu->ready.len; ++i) {
        uint64_t witness;
        TbTerm proof = tb_result_field(store, menu->ready.items[i], 2u, 1u);
        if (!proof_ordinal(term_label(store, proof), &witness) || witness != ordinal) return ORDER_INVALID;
    }
    if (menu->queued) {
        frontier->phase = WORD_OFFER;
        return ORDER_WORK;
    }
    if (!menu->ready.len) {
        if (menu->arms) return ORDER_WORK;
        job->key = tb_kid(store, menu->offer, 3u);
        word_retire_menu(frontier, frontier->active_menu);
        frontier->phase = WORD_OFFER;
        return ORDER_WORK;
    }
    return word_enqueue_menu(frontier, job, menu);
}
#endif

#if WORD_ARM_PLAN || PC_ORDERED_JOIN
/* A settled declaration supplies an ordered batch. Its queue entry
 * exposes one child at a time and retains the cursor between children. */
static OrderStatus word_menu_next(WordFrontier *frontier, TbStore *store, WordJob *job) {
    WordMenu *menu = &frontier->menus[job->menu - 1u];
#if PC_ORDERED_JOIN
    if (menu->producer) {
        frontier->active_menu = job->menu;
        frontier->phase = WORD_JOIN;
        return ORDER_WORK;
    }
#endif
    if (menu->ready.len) {
        if (!tb_work_tick(store)) return ORDER_WORK;
        TbTerm answer = menu->ready.items[menu->head];
        OrderStatus status = word_child(store, menu->offer, &menu->parent, answer, job->address, job->menu, job);
        if (status != ORDER_WORK) return status;
        ++menu->next_slot;
        if (++menu->head == menu->ready.len) {
            tb_list_free(&menu->ready);
            menu->head = 0;
        }
    } else if (menu->arms) {
        frontier->active_menu = job->menu;
        frontier->phase = WORD_ARM;
    } else {
        if (!menu->next_slot) return ORDER_INVALID;
        word_retire_menu(frontier, job->menu);
        ++frontier->current.head;
    }
    return ORDER_WORK;
}
#endif

#if PC_ORDERED_JOIN
static OrderStatus word_begin_join(WordFrontier *frontier, TbStore *store, const WordJob *job, TbTerm offer) {
    if (!frontier->joins) {
        frontier->joins = calloc(1u, sizeof(*frontier->joins));
        if (!frontier->joins) return ORDER_UNAVAILABLE;
    }
    WordMenu *menu = word_new_menu(frontier, job, offer);
    if (!menu) return ORDER_UNAVAILABLE;
    TbTerm subject = tb_kid(store, offer, 2u);
    if (!graph_vertex(store, subject)) return ORDER_INVALID;
    OrderStatus status = guest_producer(frontier->joins, store, subject, &menu->producer);
    if (status != ORDER_WORK) return status;
    frontier->phase = WORD_JOIN;
    return ORDER_WORK;
}

static OrderStatus word_join_next(WordFrontier *frontier, RetainedCalls *calls, TbStore *store, WordJob *job) {
    WordMenu *menu = &frontier->menus[frontier->active_menu - 1u];
    TbTerm reply;
    bool done;
    OrderStatus status = guest_pull(frontier->joins, calls->owner->ctx, menu->producer, menu->next_slot, frontier->end,
                                    &reply, &done);
    if (status != ORDER_WORK) return status;
    if (reply) {
        if (menu->queued && !tb_work_tick(store)) return ORDER_WORK;
        if (!menu->queued || menu->next_slot) {
            TbList singleton = {.items = &reply, .len = 1u};
            status = word_sort_menu(frontier, store, &singleton);
            if (status != ORDER_WORK) return status;
        }
        if (!menu->queued) return word_enqueue_menu(frontier, job, menu);
        status = word_child(store, menu->offer, &menu->parent, reply, job->address, job->menu, job);
        if (status != ORDER_WORK) return status;
        ++menu->next_slot;
    } else if (done) {
        if (menu->queued) ++frontier->current.head;
        else job->key = tb_kid(store, menu->offer, 3u);
        word_retire_menu(frontier, frontier->active_menu);
    } else return ORDER_WORK;
    frontier->phase = WORD_OFFER;
    return ORDER_WORK;
}
#endif

static inline OrderStatus word_return(WordFrontier *frontier, TbStore *store, WordJob *job,
                                 TbTerm value, TbList *published) {
    if (!graph_vertex(store, value)) return ORDER_INVALID;
    TbTerm history;
    OrderStatus status = word_history(store, frontier, job->history, &history);
    if (status != ORDER_WORK) return status;
    if (job->frame) {
#if WORD_SCOPED_FRAME
        const WordFrame *frame = &frontier->frames[job->frame - 1u];
        if (frame->name) {
            value = tb_close_lam(store, frame->name, value);
            history = tb_close_lam(store, frame->name, history);
            if (!value || !history) return ORDER_UNAVAILABLE;
            if (!tb_scope_returns(store, value, frame->owner) ||
                !tb_scope_returns(store, history, frame->owner)) return ORDER_INVALID;
        }
#endif
        frontier->returned = value;
        frontier->inside = history;
        frontier->phase = WORD_RESUME;
        return ORDER_WORK;
    }
    TbTerm fields[] = {value, history, TB_INT(0), frontier->done};
    TbTerm answer = tb_try_intern(store, TB_TAG_AP_DYN, 4u, TB_NF_RESULTS, 0u, fields);
    if (!answer || published->len == UINT32_MAX) return ORDER_UNAVAILABLE;
    if (published->len == published->cap) {
        TbTerm *items = graph_reserve(realloc, published->items, &published->cap,
                                      published->len + 1u, sizeof(*items));
        if (!items) return ORDER_UNAVAILABLE;
        published->items = items;
    }
    published->items[published->len++] = answer;
    return word_consume(frontier, job);
}

static OrderStatus word_offer(WordFrontier *frontier, TbStore *store, WordJob *job,
                               const TbList *answers, TbList *published) {
    if (!answers->len) return word_consume(frontier, job);
    if (answers->len != 1u || !graph_vertex(store, answers->items[0])) return ORDER_INVALID;
    TbTerm offer = answers->items[0];
#ifdef pc_TAG_PcValue_1
    if (tb_has_tag_arity(store, offer, pc_TAG_PcValue_1, 1u))
        return word_return(frontier, store, job, tb_kid(store, offer, 0u), published);
#else
    (void)published;
#endif
#ifdef pc_TAG_PcTry_4
    if (tb_has_tag_arity(store, offer, pc_TAG_PcTry_4, 4u)) {
        frontier->offer = offer;
        frontier->phase = WORD_MENU;
        return ORDER_WORK;
    }
#endif
#if WORD_ARM_PLAN && defined(pc_TAG_PcTryArms_5)
    if (tb_has_tag_arity(store, offer, pc_TAG_PcTryArms_5, 5u))
        return word_begin_arms(frontier, store, job, offer, false);
#endif
#if WORD_PROBE_PLAN
    if (tb_has_tag_arity(store, offer, pc_TAG_PcTryProbe_5, 5u))
        return word_begin_arms(frontier, store, job, offer, word_has_peer(frontier, job));
#endif
#if PC_ORDERED_JOIN
    if (tb_has_tag_arity(store, offer, pc_TAG_PcTryJoin_4, 4u))
        return word_begin_join(frontier, store, job, offer);
#endif
#if PC_WORD_RESUME && defined(pc_TAG_PcDescend_3)
    if (tb_has_tag_arity(store, offer, pc_TAG_PcDescend_3, 3u)) {
        TbTerm child = tb_kid(store, offer, 0u);
        if (!graph_vertex(store, child)) return ORDER_INVALID;
        WordFrame frame = {.caller = tb_kid(store, offer, 1u), .port = tb_kid(store, offer, 2u),
                           .before = job->history, .previous = job->frame};
#if WORD_SCOPED_FRAME
        if (job->frame) frame.owner = frontier->frames[job->frame - 1u].owner;
        OrderStatus scope = word_open_scope(store, &frame, &child);
        if (scope != ORDER_WORK) return scope;
#endif
        if (frontier->frame_count == UINT32_MAX) return ORDER_UNAVAILABLE;
        if (frontier->frame_count == frontier->frame_capacity) {
            WordFrame *frames = graph_reserve(realloc, frontier->frames, &frontier->frame_capacity,
                                              frontier->frame_count + 1u, sizeof(*frames));
            if (!frames) return ORDER_UNAVAILABLE;
            frontier->frames = frames;
        }
        frontier->frames[frontier->frame_count++] = frame;
        job->frame = frontier->frame_count;
        job->key = child;
        job->history = frontier->end;
        return ORDER_WORK;
    }
#endif
    return ORDER_INVALID;
}

static bool word_start(WordFrontier *frontier, pc_Ctx *ctx, TbCallRun *table,
                        const WordJob *job, TbTerm sort, TbTerm subject) {
    switch (frontier->phase) {
    case WORD_SEED: return pc_start_ask_must_seed(ctx, table, sort, subject);
    case WORD_OFFER: return pc_start_ask_word_offer(ctx, table, job->key);
    case WORD_MENU: return pc_start_ask_guest_step(ctx, table, tb_kid(&ctx->S, frontier->offer, 2u));
    case WORD_JOIN: return false;
    case WORD_PROBE:
#if WORD_PROBE_PLAN
        return pc_start_ask_guest_direct(ctx, table,
            tb_kid(&ctx->S, frontier->menus[frontier->active_menu - 1u].offer, 2u));
#else
        return false;
#endif
    case WORD_ARM:
#if WORD_ARM_PLAN
    {
        const WordMenu *menu = &frontier->menus[frontier->active_menu - 1u];
        return pc_start_ask_guest_arm(ctx, table, tb_kid(&ctx->S, menu->arms, 0u),
                                      tb_kid(&ctx->S, menu->offer, 2u));
    }
#else
        return false;
#endif
    case WORD_RESUME:
#if PC_WORD_RESUME
        return pc_start_ask_word_resume(ctx, table, frontier->frames[job->frame - 1u].caller, frontier->returned);
#else
        return false;
#endif
    }
    return false;
}

static OrderStatus word_advance(WordFrontier *frontier, RetainedCalls *calls, TbTerm sort, TbTerm subject,
                                 uint64_t quota, TbList *published) {
    pc_Ctx *ctx = calls->owner->ctx;
    TbCallRun *table = &calls->table;
    TbStore *store = &ctx->S;
    if (!frontier->end) {
        frontier->end = tb_sym_intern(store, "PcEnd");
        frontier->done = tb_sym_intern(store, "PcDone");
    }
    for (;;) {
        if (frontier->phase == WORD_OFFER && frontier->current.head == frontier->current.length) {
            if (!frontier->later.length) return ORDER_EXHAUSTED;
            WordQueue recycled = frontier->current;
            frontier->current = frontier->later;
            frontier->later = (WordQueue){.items = recycled.items, .capacity = recycled.capacity};
            ++frontier->depth;
        }
        WordJob *job = frontier->phase == WORD_SEED ? NULL : &frontier->current.items[frontier->current.head];
#if WORD_ARM_PLAN || PC_ORDERED_JOIN
        if (frontier->phase == WORD_OFFER && !job->key && job->menu) {
            OrderStatus ready = word_menu_next(frontier, store, job);
            if (ready != ORDER_WORK || store->exhausted) return ready;
            continue;
        }
#endif
#if PC_ORDERED_JOIN
        if (frontier->phase == WORD_JOIN) {
            OrderStatus ready = word_join_next(frontier, calls, store, job);
            if (ready != ORDER_WORK || frontier->phase == WORD_JOIN) return ready;
            continue;
        }
#endif
        if (!frontier->started) {
            /* A cached private result still advances the controller. */
            if (!tb_work_tick(store)) return ORDER_WORK;
#if WORD_PROBE_PLAN
            if (frontier->phase == WORD_ARM) {
                TbTerm known = word_probe_answer(store, &frontier->menus[frontier->active_menu - 1u]);
                if (known) {
                    if (!tb_call_run_current(table)) return order_read_stop(table->failure);
                    TbList direct = {.items = &known, .len = 1u};
                    OrderStatus ready = word_arm_ready(frontier, store, job, &direct);
                    if (ready != ORDER_WORK) return ready;
                    continue;
                }
            }
#endif
            if (!word_start(frontier, ctx, table, job, sort, subject)) return order_read_stop(table->failure);
            frontier->started = true;
        }
        TbCallRunStatus status = retained_calls_settle(calls);
        if (status != TB_CALL_RUN_DONE) return order_read_stop(status);
        frontier->started = false;
        const TbList *answers = &table->root->answers;
        switch (frontier->phase) {
        case WORD_SEED:
            if (answers->len != 1u) return ORDER_INVALID;
            if (!word_queue_reserve(&frontier->current, 1u)) return ORDER_UNAVAILABLE;
            frontier->current.items[frontier->current.length++] = (WordJob){.key = answers->items[0],
                                                                           .history = frontier->end};
            frontier->phase = WORD_OFFER;
            break;
        case WORD_OFFER: {
            OrderStatus offered = word_offer(frontier, store, job, answers, published);
            if (offered != ORDER_WORK) return offered;
            if (published->len == quota) return ORDER_SATISFIED;
            break;
        }
        case WORD_MENU: {
            OrderStatus branched = word_branch(frontier, store, job, answers);
            if (branched != ORDER_WORK) return branched;
            frontier->phase = WORD_OFFER;
            break;
        }
        case WORD_JOIN: return ORDER_INVALID;
        case WORD_PROBE:
#if WORD_PROBE_PLAN
        {
            OrderStatus ready = word_probe_ready(frontier, store, job, answers);
            if (ready != ORDER_WORK) return ready;
            break;
        }
#else
            return ORDER_INVALID;
#endif
        case WORD_ARM:
#if WORD_ARM_PLAN
        {
            OrderStatus ready = word_arm_ready(frontier, store, job, answers);
            if (ready != ORDER_WORK) return ready;
            break;
        }
#else
            return ORDER_INVALID;
#endif
        case WORD_RESUME:
#if PC_WORD_RESUME && defined(pc_TAG_PcVisit_3)
            if (answers->len != 1u) return ORDER_INVALID;
            WordFrame frame = frontier->frames[job->frame - 1u];
            job->key = answers->items[0];
            job->history = word_intern(store, pc_TAG_PcVisit_3, 3u,
                                        (TbTerm[]){frame.port, frontier->inside, frame.before});
            if (!job->history) return ORDER_UNAVAILABLE;
            job->frame = frame.previous;
            frontier->phase = WORD_OFFER;
            break;
#else
            return ORDER_INVALID;
#endif
        }
    }
}

/* The first unfinished address is a lower bound on replies still possible. */
static bool word_write_bound(FILE *out, const WordFrontier *frontier) {
    if (frontier->phase == WORD_SEED) return fputs("[]", out) >= 0;
    if (frontier->current.head == frontier->current.length) return false;
    uint32_t depth = frontier->depth;
    uint32_t *slots = depth ? calloc(depth, sizeof(*slots)) : NULL;
    if (depth && !slots) return false;
    uint32_t address = frontier->current.items[frontier->current.head].address;
    for (uint32_t i = depth; i; --i) {
        if (!address || address > frontier->address_count) {
            free(slots);
            return false;
        }
        WordAddress frame = frontier->addresses[address - 1u];
        slots[i - 1u] = frame.slot;
        address = frame.previous;
    }
    bool valid = !address && fputc('[', out) != EOF;
    for (uint32_t i = 0; valid && i < depth; ++i)
        valid = fprintf(out, "%s%" PRIu32, i ? "," : "", slots[i]) >= 0;
    free(slots);
    return valid && fputc(']', out) != EOF;
}
