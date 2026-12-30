/* Events use world-local indices. A serialized history contains neither
 * the holder of a grant nor an address that can be used to execute it.
 * The current data version depends on successful commits, not on how
 * often a proposal was inspected or refused. */
typedef struct RelayEvent {
    Atom *entry;
    struct RelayEvent *next;
} RelayEvent;

typedef struct {
    Arena arena;
    RelayEvent *first, *last;
    int64_t count, version;
} RelayHistory;

typedef struct {
    Space *space;
    RelayHistory *history;
    struct RelayOrigins *origins;
    bool sealed;
} RelayWorld;

static void relay_free_world(void *p) {
    RelayWorld *world = p;
    relay_free_space(world->space);
    free(world->origins);
    if (world->history) {
        arena_free(&world->history->arena);
        free(world->history);
    }
    free(world);
}

static RelayWorld *relay_world(TmMachine *m, Atom *owner) {
    return cetta_native_handle_get_owned(m->context, owner, relay_owner_kind);
}

static RelayEvent *relay_prepare_event(RelayHistory *h, Arena *a, const char *tag, Atom *payload,
                                        const int64_t *parents, size_t count) {
    if (h->count == INT64_MAX || count > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **edges = count ? arena_alloc(a, count * sizeof *edges) : NULL;
    if (count && !edges) return NULL;
    for (size_t i = 0; i < count; ++i) {
        if (parents[i] <= 0 || parents[i] > h->count) return NULL;
        edges[i] = atom_int(a, parents[i]);
        if (!edges[i]) return NULL;
    }
    Atom *what = atom_symbol(a, tag);
    if (!what) return NULL;
    if (payload) {
        Atom *copy = atom_deep_copy_single(a, payload);
        if (!copy || !(what = atom_expr2(a, what, copy))) return NULL;
    }
    Atom *row[] = {atom_symbol(a, "Event"), atom_int(a, h->count + 1), atom_expr(a, edges, count), what};
    RelayEvent *event = arena_alloc(a, sizeof *event);
    if (!row[0] || !row[1] || !row[2] || !event || !(event->entry = atom_expr(a, row, 4))) return NULL;
    event->next = NULL;
    return event;
}

static int64_t relay_link_event(RelayHistory *h, RelayEvent *event) {
    if (h->last) h->last->next = event;
    else h->first = event;
    h->last = event;
    return ++h->count;
}

/* Report retained history separately from execution fuel. This does
 * not traverse events, export payloads or allocate in the world. The
 * total includes the recorder and its arena's live allocations, not
 * unused block capacity, the world or its grants. */
static Atom *relay_history_usage(TmMachine *m, const RelayHistory *h) {
    size_t bytes = 0;
    if (h) {
        size_t live = arena_accounted_live_bytes(&h->arena);
        if (live > INT64_MAX - sizeof *h) return NULL;
        bytes = live + sizeof *h;
    }
    Arena *a = &m->arena;
    Atom *fields[] = {atom_symbol(a, "HistoryUsage"), atom_int(a, h ? h->count : 0),
                      atom_int(a, (int64_t)bytes)};
    if (!fields[0] || !fields[1] || !fields[2]) return NULL;
    return atom_expr(a, fields, 3);
}

static Atom *relay_event_list(TmMachine *m, RelayHistory *h) {
    Arena *a = &m->arena;
    if (!h) return atom_symbol(a, "not-recording");
    if ((uint64_t)h->count >= SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **xs = work(m, (h->count + 1u) * sizeof *xs);
    if (!xs || !(xs[0] = atom_symbol(a, "History"))) return NULL;
    size_t i = 1;
    for (RelayEvent *event = h->first; event; event = event->next) {
        if (!cetta_eval_episode_step(&m->episode, 1)) return NULL;
        xs[i] = atom_deep_copy_single(a, event->entry);
        if (!xs[i++]) return NULL;
    }
    return atom_expr(a, xs, i);
}

static Atom *relay_world_adopt(TmMachine *m, Space *space, Atom *seed) {
    if (!space) return NULL;
    RelayWorld *w = calloc(1, sizeof *w);
    if (!w) { relay_free_space(space); return NULL; }
    w->space = space;
    if (seed) {
        RelayHistory *h = calloc(1, sizeof *h);
        if (!h || !arena_try_init_detached(&h->arena)) {
            free(h);
            relay_free_world(w);
            return NULL;
        }
        w->history = h;
        RelayEvent *first = relay_prepare_event(h, &h->arena, "Initial", seed, NULL, 0);
        if (!first) { relay_free_world(w); return NULL; }
        h->version = relay_link_event(h, first);
    }
    return relay_publish(m, relay_owner_kind, w, relay_free_world);
}

/* Allocate every node of a multi-offer attempt before exposing any.
 * One proposal per candidate, even if an observer cannot distinguish
 * their public payloads. */
static Atom *relay_record_offers(TmMachine *m, RelayHistory *h, RelayGrant **grants,
                                  size_t n, Atom *answer) {
    if (!answer || !h) return answer;
    if (n >= SIZE_MAX / sizeof(int64_t)) return NULL;
    int64_t *parents = work(m, (n + 1) * sizeof *parents);
    if (!parents) return NULL;
    parents[0] = h->version;
    for (size_t j = 0; j < n; ++j) parents[j+1] = grants[j]->issued;
    bool many = relay_tagged(answer, "Offers");
    size_t count = many ? answer->expr.len - 1 : 1;
    if (!count || count > SIZE_MAX / sizeof(RelayProposal *)) return NULL;
    RelayProposal **items = work(m, count * sizeof *items);
    if (!items) return NULL;
    RelayHistory batch = {.count = h->count};
    for (size_t i = 0; i < count; ++i) {
        Atom *token = many ? answer->expr.elems[i+1] : answer;
        RelayProposal *p = cetta_native_handle_get_owned(m->context, token, relay_proposal_kind);
        if (!p && (many || !relay_data(token))) return NULL;
        RelayEvent *event = relay_prepare_event(&batch, &h->arena, p ? "Proposed" : "NoProposal",
                                                p ? p->made : token, parents, n+1);
        if (!event) return NULL;
        items[i] = p;
        relay_link_event(&batch, event);
    }
    for (size_t i = 0; i < count; ++i)
        if (items[i]) items[i]->proposed = h->count + (int64_t)i + 1;
    h->last->next = batch.first;
    h->last = batch.last;
    h->count = batch.count;
    return answer;
}
