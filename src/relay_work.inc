/* Paged computations use the same machine and occurrence queue as a
 * top-level evaluation. A view is data; only a retained owner can advance
 * the queue. The surrounding world and engine locks guard all operations. */

typedef struct {
    TmMachine machine;
    Arena capsule;
    Atom *module;
    Atom *watch_grant, *watch_ticket;
    Registry private_names;
    bool isolated;
    uint64_t modules;   /* the state of those that the home links */
    uint64_t id, revision;
    uint64_t delivered;
    CettaIndex first;
    uint64_t steps;
    bool running;
    bool cancelled;
} RelayWork;

static const char relay_work_kind[] = "relay-work";

typedef struct { RelayWork *work; } RelayOwner;

static void relay_work_drop(void *resource) {
    RelayOwner *owner = resource;
    RelayWork *w = owner->work;
    free(owner);
    if (!w) return;
    if (!w->cancelled) machine_dispose(&w->machine);
    if (w->isolated) {
        registry_free(&w->private_names);
        arena_free(&w->capsule);
    }
    free(w);
}

/* Moving the right to resume does not move the underlying machine.
 * Allocate and authenticate the successor before invalidating aliases. */
static Atom *relay_handoff(TmMachine *parent, RelayOwner *from) {
    RelayOwner *to = calloc(1, sizeof *to);
    if (!to) return NULL;
    Atom *handle = relay_publish(parent, relay_work_kind, to, relay_work_drop);
    if (!handle) return NULL;
    uint64_t id;
    if (!cetta_native_handle_arg(handle, relay_work_kind, &id)) return NULL;
    to->work = from->work;
    from->work = NULL;
    to->work->id = id;
    to->work->revision = 0;
    return handle;
}

static Atom *relay_work_new(TmMachine *parent, Atom *term, bool live, Atom *handle) {
    RelayModule *module = handle ? cetta_native_handle_get_owned(parent->context, relay_module_kind,
                                                               handle) : NULL;
    if (handle && (!module || live || atom_has_vars(term) || !relay_data(term)))
        return atom_symbol(&parent->arena, "not-closed-search");
    RelayWork *w = calloc(1, sizeof *w);
    if (!w) return NULL;
    if (atom_has_vars(term)) parent->escaped_locals = true;
    if (module) {
        if (!arena_try_init_detached(&w->capsule)) { free(w); return NULL; }
        w->module = atom_deep_copy(&w->capsule, handle);
        if (!w->module || !registry_try_init(&w->private_names)) {
            arena_free(&w->capsule);
            free(w);
            return NULL;
        }
        w->isolated = true;
    }
    TmMachine *child = &w->machine;
    child->live = live;
    if (!machine_start(child, parent->context, module ? module->space : parent->space,
                       module ? &w->private_names : parent->registry,
                       term, NULL, NULL, !live, TM_VALUES_ONLY, module ? module->program : NULL)) {
        machine_dispose(child);
        if (w->isolated) { registry_free(&w->private_names); arena_free(&w->capsule); }
        free(w);
        return NULL;
    }
    child->checkpoint = space_read_token(child->home);
    child->retain_reads = !live && !module;
    w->modules = space_module_dependency_epoch(child->home);
    child->root.program = space_theory_token(child->home);
    child->fifo = true;
    RelayOwner fresh = {w};
    Atom *owner = relay_handoff(parent, &fresh);
    if (!owner) {
        machine_dispose(child);
        if (w->isolated) { registry_free(&w->private_names); arena_free(&w->capsule); }
        free(w);
    }
    return owner;
}

static bool relay_natural(Atom *a) {
    return a->kind == ATOM_GROUNDED && a->ground.gkind == GV_INT && a->ground.ival >= 0;
}

static bool relay_reads_current(TmMachine *m) {
    return !m->retain_reads || (space_read_token_matches_live_space(m->checkpoint, m->home) &&
        collection_current(m, &m->root) && names_current(m, m->names_read));
}

/* Whether all that happened to a Space since then is that atoms were added
 * to its own. */
static bool relay_only_appended(Space *space, SpaceReadToken then, uint64_t modules) {
    return then.space == space && space_read_token_prefix_intact(then) &&
        space_module_dependency_epoch(space) == modules && append_readable(space);
}

/* Check the old reads, not the next expression in the queue. An added atom
 * must miss every key, by a value or by its head and number of fields. */
static bool relay_disjoint_suffix(TmMachine *parent, TmMachine *m, const TmRead *read) {
    Space *space = read->owner->ground.ptr;
    if (space_read_token_matches_live_space(read->version, space)) return true;
    if (!read->keys || !relay_only_appended(space, read->version, read->modules)) return false;
    CETTA_SCOPED_SPACE_OBSERVE(scan, space);
    CettaCount end = space_length64(space);
    for (CettaIndex i = read->own; i < end; ++i) {
        Atom *added = space_get_at64(space, i);
        bool rigid = rigid_key(m, added) && !atom_has_vars(added) &&
            relay_record_view(&m->program->binders, &parent->arena, added) == added;
        for (const TmReadKey *key = read->keys; key; key = key->next) {
            if (!cetta_eval_episode_step(&parent->episode, 1)) return false;
            if (!key->pattern) {
                /* Compare only with closed flat additions whose visible
                 * constructor is known to be their stored constructor. */
                if (!rigid || (key->length == added->expr.len &&
                    key->head == atom_symbol_current_id(added->expr.elems[0]))) return false;
            } else if (rigid ? flat_read_refutes(m, key->pattern, added, NULL) != 1 :
                       can_meet(m, key->pattern, added)) return false;
        }
    }
    return true;
}

/* Every nested read is also recorded on the root. Validate that
 * union first. No version, ticket, or branch changes on refusal. */
static Atom *relay_revalidate(TmMachine *parent, RelayWork *w) {
    TmMachine *m = &w->machine;
    Arena *a = &parent->arena;
    if (!m->retain_reads) return atom_symbol(a, "protected");
    if (relay_reads_current(m)) return atom_symbol(a, "current");
    if (m->error || w->revision >= INT64_MAX || m->space != m->home ||
        !space_theory_token_matches_live_space(m->root.program, m->home) ||
        !names_current(m, m->names_read)) goto invalid;
    if (!space_read_token_matches_live_space(m->checkpoint, m->home) &&
        !relay_only_appended(m->home, m->checkpoint, w->modules)) goto invalid;
    for (TmRead *r = m->root.reads; r; r = r->next)
        if (!read_captures_current(m, r) || !relay_disjoint_suffix(parent, m, r)) goto invalid;
    for (TmCollector *c = m->collectors; c; c = c->next)
        if ((c->caller || c->closing) && !space_theory_token_is_current(c->program)) goto invalid;

    Atom *answer = atom_symbol(a, "revalidated");
    if (!answer || tm_capacity_failed()) return NULL;
    for (TmCollector *c = &m->root; c; c = c == &m->root ? m->collectors : c->next) {
        if (c != &m->root && !c->caller && !c->closing) continue;
        for (TmRead *r = c->reads; r; r = r->next) {
            Space *s = r->owner->ground.ptr;
            r->version = space_read_token(s);
            if (r->keys) r->own = space_length64(s);
        }
    }
    m->checkpoint = space_read_token(m->home);
    ++w->revision;
    return answer;
invalid:
    return atom_symbol(a, "invalidated");
}

static Atom *relay_work_view(Arena *arena, const RelayWork *w) {
    const TmMachine *m = &w->machine;
    CettaCount ready;
    int64_t waiting = 0;
    if (!ready_count(m, &ready) || ready > INT64_MAX) return NULL;
    for (TmBranch *b = m->suspended; b; b = b->next) ++waiting;
    Atom *fields[] = {atom_symbol(arena, "Frontier"), atom_int(arena, (int64_t)w->delivered),
        atom_int(arena, (int64_t)ready), atom_int(arena, waiting),
        atom_symbol(arena, m->fifo ? "fifo" : "dfs"), atom_int(arena, (int64_t)w->steps)};
    for (size_t i = 0; i < 6; ++i) if (!fields[i]) return NULL;
    return atom_expr(arena, fields, 6);
}

/* A single grant and its own proposal. The query pins both handles;
 * the grant pins the world. Borrow the resources only within the
 * current locked operation. Never cache the authorization decision. */
typedef struct RelayWatch {
    RelayWorld *world;
    RelayGrant *grant;
    RelayProposal *ticket;
    TmMachine *caller;
    struct RelayWatch *outer;
} RelayWatch;

static const char *relay_watch_check(RelayWatch *watch) {
    return relay_denial(watch->caller, watch->world, watch->ticket,
                        &watch->grant, 1, false, NULL);
}

/* All sources passed on entry. Only the leaf has taken a step.
 * The outermost lost caller determines the entire undeliverable
 * suffix: do not walk the same chain again for each return. */
static RelayWatch *relay_delivery_cut(RelayWatch *watch, const char **why) {
    RelayWatch *cut = NULL;
    for (; watch; watch = watch->outer) {
        const char *reason = relay_watch_check(watch);
        if (reason) {
            cut = watch;
            *why = reason;
        }
    }
    return cut;
}

static const char *relay_watch_pair(TmMachine *parent, Atom *right, RelayProposal *p,
                                     RelayWatch *watch) {
    RelayGrant *g = cetta_native_handle_get_owned(parent->context, relay_grant_kind, right);
    uint64_t id;
    if (!g || !p || p->members || !cetta_native_handle_arg(right, relay_grant_kind, &id) ||
        p->grant != id) return "unauthorized";
    RelayWorld *world = relay_world(parent, g->owner);
    if (!world) return "unauthorized";
    *watch = (RelayWatch){world, g, p, parent, parent->watches};
    return relay_watch_check(watch);
}

static const char *relay_watch_resolve(TmMachine *parent, Atom *right, Atom *ticket,
                                        RelayWatch *watch) {
    RelayProposal *p = cetta_native_handle_get_owned(parent->context, relay_proposal_kind, ticket);
    return relay_watch_pair(parent, right, p, watch);
}

static Atom *relay_interrupted(Arena *a, const char *why) {
    return atom_expr2(a, atom_symbol(a, "interrupted"), atom_symbol(a, why));
}

/* Narrow the existing owner, including its aliases. A module keeps its
 * private read-only registry. The caller supplies authority at each visit.
 * The query arena survives tail calls and transfer of the owner. */
static Atom *relay_pin_watch(TmMachine *parent, Arena *pins, Atom **grant, Atom **proposal,
                             Atom *right, Atom *ticket) {
    Arena *a = &parent->arena;
    RelayWatch watch;
    const char *why = relay_watch_resolve(parent, right, ticket, &watch);
    if (why) return relay_interrupted(a, why);
    Atom *answer = atom_symbol(a, "watching");
    Atom *g = atom_deep_copy(pins, right);
    Atom *p = atom_deep_copy(pins, ticket);
    if (!answer || !g || !p) return NULL;
    *grant = g;
    *proposal = p;
    return answer;
}

static Atom *relay_watch(TmMachine *parent, RelayWork *w, Atom *right, Atom *ticket) {
    if ((w->machine.read_only && !w->isolated) || w->watch_grant)
        return atom_symbol(&parent->arena, "protected");
    return relay_pin_watch(parent, &w->machine.query.arena, &w->watch_grant,
                           &w->watch_ticket, right, ticket);
}

/* A parked pull remembers its own request and the owner's cut. Only
 * the visit between enter and leave borrows addresses and permissions. */
typedef struct RelayPull RelayPull;
typedef struct {
    RelayPull *outer;
    TmMachine *caller;
    RelayWork *work;
    RelayWatch watch;
    const char *halt;
    CettaIndex stop;
} RelayVisit;

struct RelayPull {
    Atom *handle;
    uint64_t revision;
    CettaIndex count;
    int fuel;
    uint64_t dispatches;
    bool tree;
    RelayVisit visit;
};

static const char *relay_page_current(TmMachine *parent, RelayWork *w) {
    TmMachine *m = &w->machine;
    if (w->running) return "busy";
    if (w->cancelled) return "cancelled";
    if ((!w->isolated && (m->home != parent->space || m->registry != parent->registry)) ||
        m->checkpoint.instance_id != space_instance_id(m->home) || !relay_reads_current(m))
        return "invalidated";
    for (TmCollector *it = m->collectors; it; it = it->next)
        if ((it->caller || it->closing) && !collection_current(m, it)) return "invalidated";
    return NULL;
}

/* A grant can lapse without a change of facts. Test its premise in
 * the suspended branch's Space, independently of the last dispatch. */
typedef struct {
    TmMachine *machine;
    Space *space;
} RelaySourceVisit;

static const char *relay_source_denial(const RelaySourceVisit *visit, Atom *owner, Atom *right) {
    TmMachine *m = visit->machine;
    RelayGrant *g = cetta_native_handle_get_owned(m->context, relay_grant_kind, right);
    RelayWorld *world = relay_world(m, owner);
    if (!world || !g || relay_world(m, g->owner) != world) return "unauthorized";
    if (g->revoked) return "revoked";
    return relay_grant_current(visit->space, g) ? NULL : "changed-theory";
}

static bool relay_source_current(void *context, Atom *owner, Atom *right) {
    return !relay_source_denial(context, owner, right);
}

/* A change only reschedules the suspended instruction. Its caller
 * still has to re-read the source under the current authority. */
static void relay_changed_sources(TmMachine *m) {
    TmBranch **at = &m->suspended;
    while (*at) {
        TmBranch *b = *at;
        const SpaceRuleGuard *rules = b->await_type ? b->await_type->rules : NULL;
        RelaySourceVisit visit = {m, b->world ? b->world : m->home};
        if (rules ? (names_current(m, b->seen->names) &&
                     space_theory_token_declarations_current(rules->token, m->home) &&
                     space_rule_guard_current(rules, m->home))
                  : !cetta_work_source_changed(b->delay, relay_source_current, &visit)) {
            at = &b->next;
            continue;
        }
        *at = b->next;
        cetta_delay_service_free(b->delay);
        b->delay = NULL;
        schedule(m, b);
    }
}

static void relay_enter_page(RelayPull *pull, TmMachine *parent, RelayWork *w,
                             RelayPull *outer) {
    RelayVisit *v = &pull->visit;
    *v = (RelayVisit){.outer = outer, .caller = parent, .work = w,
        .stop = UINT64_MAX - w->first < pull->count ? UINT64_MAX : w->first + pull->count};
    TmMachine *child = &w->machine;
    child->episode = cetta_eval_episode_begin(&parent->episode, pull->fuel);
    child->episode.count_steps = true;
    w->running = true;
    child->tree_visit = parent->tree_visit || pull->tree;
    child->rationed = parent->rationed || pull->dispatches != UINT64_MAX;
    child->pin_pull = !pull->tree && (!child->tree_visit || pull->dispatches != UINT64_MAX);
    child->watches = parent->watches;
    if (w->watch_grant) {
        /* Installation authenticates the unique grant of this ticket.
         * In the same checking space its outer use already dominates:
         * one denial stops both. Never equate two issues of one rule. */
        RelayWatch *enclosing = parent->watches;
        RelayProposal *ticket = cetta_native_handle_get_owned(parent->context, relay_proposal_kind, w->watch_ticket);
        if (!enclosing || parent->space != enclosing->caller->space || ticket != enclosing->ticket) {
            v->halt = relay_watch_pair(parent, w->watch_grant, ticket, &v->watch);
            if (!v->halt) child->watches = &v->watch;
        }
    }
    if (!v->halt && !child->read_only && pull->dispatches && pull->count && child->suspended)
        relay_changed_sources(child);
}

static bool relay_can_advance(RelayPull *pull) {
    RelayVisit *v = &pull->visit;
    TmMachine *child = &v->work->machine;
    return !v->halt && pull->dispatches && child->pending && !child->error &&
        child->output.len < v->stop && child->episode.completion == CETTA_EVAL_COMPLETE;
}

static CettaEvalCompletion relay_leave_page(RelayPull *pull) {
    RelayVisit *v = &pull->visit;
    RelayWork *w = v->work;
    TmMachine *child = &w->machine;
    child->watches = NULL;
    child->tree_visit = false;
    child->pin_pull = false;
    w->running = false;
    uint64_t spent = child->episode.steps_spent;
    w->steps = UINT64_MAX - w->steps < spent ? UINT64_MAX : w->steps + spent;
    CettaEvalCompletion end = child->episode.completion;
    /* A local pause is a value. Interruption by the caller is not. */
    if (pull->fuel >= 0) {
        if (end == CETTA_EVAL_INCOMPLETE_FUEL &&
            child->episode.budget_initial == (uint64_t)pull->fuel)
            child->episode.completion = CETTA_EVAL_COMPLETE;
        pull->fuel -= (int)spent;
    }
    cetta_eval_episode_end(&child->episode);
    return end;
}

/* Drain only after the entire page is constructed. On allocation refusal
 * these answers still belong to the child; no step is replayed. */
static Atom *relay_deliver_page(RelayPull *pull, CettaEvalCompletion end) {
    RelayVisit *v = &pull->visit;
    TmMachine *parent = v->caller;
    RelayWork *w = v->work;
    TmMachine *child = &w->machine;
    Arena *a = &parent->arena;
    CettaIndex count = pull->count, stop = v->stop;
    const char *halt = v->halt;
    /* A parked module pull can already have answers in its private bank.
     * A denied visit cannot export them, even as part of an interruption. */
    if (halt && w->isolated && w->watch_grant) {
        Atom *status = relay_interrupted(a, halt);
        return status ? atom_expr3(a, atom_symbol(a, "Page"), atom_unit(a), status) : NULL;
    }
    AnswerBank *bank = &child->output;
    CettaIndex available = bank->len - w->first;
    CettaIndex n = available < count ? available : count;
    if (n > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **values = n ? work(parent, n * sizeof *values) : NULL;
    if (n && !values) return NULL;
    for (CettaIndex i = 0; i < n; ++i) {
        const AnswerRecord *entry = answer_bank_get(bank, w->first + i);
        Atom *observed = bindings_apply_graph((Bindings *)&entry->bindings, a, entry->result);
        if (w->isolated && observed && (!relay_data(observed) || atom_has_vars(observed) ||
            entry->bindings.eq_len || bindings_prime_present(&entry->bindings) ||
            variant_instance_present(&entry->variant))) return atom_symbol(a, "not-closed-data");
        values[i] = observed ? atom_deep_copy(a, observed) : NULL;
        if (!values[i]) return NULL;
    }
    Atom *status = NULL;
    if (child->error) {
        Atom *error = w->isolated && !relay_data(child->error)
            ? atom_symbol(a, "refused") : atom_deep_copy(a, child->error);
        if (error) status = atom_expr2(a, atom_symbol(a, "fault"), error);
    } else if (halt) {
        status = relay_interrupted(a, halt);
    } else {
        bool yielded = child->pending && bank->len < stop;
        status = atom_symbol(a, end == CETTA_EVAL_INCOMPLETE_FUEL || yielded ? "paused" :
            child->pending || available > n ? "more" : child->suspended ? "waiting" : "complete");
    }
    Atom *items = atom_expr(a, values, n);
    Atom *page = status && items ? atom_expr3(a, atom_symbol(a, "Page"), items, status) : NULL;
    if (!page) return NULL;
    w->delivered += n;
    w->first += n;
    if (w->first == bank->len) {
        w->first = 0;
        answer_bank_free(bank);
        answer_bank_init(bank);
    }
    return page;
}

static void relay_tick(RelayPull *pull) {
    TmMachine *m = &pull->visit.work->machine;
    if (pull->dispatches && pull->dispatches != UINT64_MAX &&
        !(m->pin_pull && m->pending && m->pending->pull))
        --pull->dispatches;
}

/* A page runs on the native stack of the one who asks for it, so work that
 * asks for work goes only as deep as that stack. The outermost page looks how
 * much there is. */
static _Thread_local struct {
    CettaEvalCStackBoundary stack;
    uint64_t depth;
} relay_pages;

static bool relay_page_fits(void) {
    if (!relay_pages.depth) eval_c_stack_boundary_capture(&relay_pages.stack);
    uintptr_t here = (uintptr_t)__builtin_frame_address(0), anchor = relay_pages.stack.anchor;
    return (here > anchor ? here - anchor : anchor - here) < relay_pages.stack.budget_bytes;
}

static Atom *relay_page(TmMachine *parent, RelayWork *w, RelayPull *pull) {
    const char *why = relay_page_current(parent, w);
    if (why) return atom_symbol(&parent->arena, why);
    if (!relay_page_fits()) {
        cetta_eval_completion_record(&parent->episode.completion, CETTA_EVAL_INCOMPLETE_STACK);
        return NULL;
    }
    ++relay_pages.depth;
    relay_enter_page(pull, parent, w, NULL);
    TmMachine *child = &w->machine;
    RelayVisit *v = &pull->visit;
    if (!v->halt && !child->watches)
        machine_advance(child, v->stop, pull->dispatches, NULL);
    else {
        while (relay_can_advance(pull)) {
            machine_advance(child, v->stop, 1, NULL);
            relay_tick(pull);
            v->halt = relay_watch_check(child->watches);
        }
    }
    --relay_pages.depth;
    CettaEvalCompletion end = relay_leave_page(pull);
    if (child->episode.completion != CETTA_EVAL_COMPLETE) {
        cetta_eval_completion_record(&parent->episode.completion, child->episode.completion);
        return NULL;
    }
    return relay_deliver_page(pull, end);
}

/* One opportunity for a pending pull. Follow the active spine iteratively:
 * a deeper request does not need another host stack frame. Only the leaf
 * starts an instruction. Return through the same callers, settling each
 * debit once. No scheduler pause is passed to user code as a child page. */
static void relay_finish_turn(TmMachine *m, Atom *answer) {
    TmBranch *b = m->pending;
    if (answer) {
        b->pull = NULL;
        b->value = answer;
    }
    if (m->fifo && b->next && (answer || !m->pin_pull)) {
        m->pending = b->next;
        b->next = NULL;
        m->pending_tail->next = b;
        m->pending_tail = b;
        m->mixed = true;
    }
}

static bool relay_resume_pull(TmMachine *m) {
    RelayPull *top = NULL;
    for (;;) {
        TmBranch *b = m->pending;
        RelayPull *pull = b->pull;
        if (!activate_world(m, b)) {
            m->episode.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
            break;
        }
        if (m->error) break;
        RelayOwner *owner = cetta_native_handle_get_owned(m->context, relay_work_kind, pull->handle);
        RelayWork *w = owner ? owner->work : NULL;
        const char *why = w ? relay_page_current(m, w) : "moved";
        if (!why && w->revision != pull->revision) why = "invalidated";
        if (!why && w->revision >= INT64_MAX) why = "invalidated";
        if (why) {
            Atom *result = atom_symbol(&m->arena, why);
            if (result) relay_finish_turn(m, result);
            else m->episode.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
            break;
        }
        pull->revision = ++w->revision;
        relay_enter_page(pull, m, w, top);
        top = pull;
        m = &w->machine;
        if (!relay_can_advance(pull)) break;
        if (!m->pending->pull) {
            machine_advance(m, pull->visit.stop, 1, NULL);
            break;
        }
    }
    const char *denial = NULL;
    RelayWatch *cut = relay_delivery_cut(m->watches, &denial);
    while (top) {
        RelayVisit *v = &top->visit;
        TmMachine *parent = v->caller;
        if (cut == &v->watch) {
            v->halt = denial;
            cut = NULL;
        }
        /* A caller losing its permission cannot consume a child page.
         * Preserve every intervening pull, not just the leaf's answers. */
        bool stopped = cut != NULL;
        relay_tick(top);
        bool more = relay_can_advance(top);
        CettaEvalCompletion end = relay_leave_page(top);
        Atom *answer = NULL;
        if (!stopped && !more && m->episode.completion == CETTA_EVAL_COMPLETE) {
            answer = relay_deliver_page(top, end);
            if (!answer) parent->episode.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
        }
        top = v->outer;
        *v = (RelayVisit){0};
        if (!stopped && parent->episode.completion == CETTA_EVAL_COMPLETE)
            relay_finish_turn(parent, answer);
        m = parent;
    }
    return m->episode.completion != CETTA_EVAL_INCOMPLETE_CAPACITY;
}

/* Detached inspection transmits neither a grant nor a captured resource.
 * The ticket identifies an occurrence in one owner's current queue. */
static Atom *inspect_leaf(Arena *a, Atom *term, void *unused) {
    (void)unused;
    if (term->kind == ATOM_GROUNDED &&
        (atom_has_thread_local_resource(term) || !relay_scalar(term) ||
         (term->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID)))
        return atom_symbol(a, "Opaque");
    return atom_deep_copy_single(a, term);
}

static bool editable(const TmMachine *m, const TmBranch *b) {
    return b->collector == &m->root && !b->provider && !b->step && !b->continuation && !b->producer &&
        !b->census && !b->delay && !b->residual && !b->retry_constraints && b->code;
}

/* A delay describes what could wake an occurrence. A root template or a
 * final let returning a variable can also describe its conditional answer.
 * A nested collector's private reply is not an outer answer. */
static bool relay_delay_goal(void *context, const CettaDelayGoal *goal) {
    Atom **slot = context;
    if (*slot || goal->client != CETTA_DELAY_CLIENT_TMETTA) return false;
    *slot = goal->goal;
    return true;
}

#include "relay_residual.inc"

static Atom *relay_obligation(TmMachine *parent, TmBranch *caller, TmMachine *m, TmBranch *b) {
    Arena *a = &parent->arena;
    Atom *goal = NULL;
    if (!m->read_only || b->collector != &m->root || b->provider || b->census ||
        b->producer || !b->delay || !cetta_delay_visit_live(b->delay, relay_delay_goal, &goal) ||
        !relay_data(goal)) return atom_symbol(a, "Protected");
    Atom *term = atom_deep_copy(a, goal);
    if (!term) return NULL;
    TmContinuation *at = b->continuation;
    if (b->retry_constraints && at && at->kind == K_ROUTE && !at->expected)
        at = at->next;
    TmContinuation *next = at ? at->next : NULL;
    Atom *row = NULL;
    if (b->retry_constraints && !at && !b->code && relay_data(b->value)) {
        /* A match at the root has already built its template. Project
         * that template and the *entire* conjunction as a single variant. */
        Atom *candidate = bindings_apply_graph(&b->bindings, a, b->value);
        if (!candidate) return NULL;
        if (!relay_data(candidate)) return atom_symbol(a, "Protected");
        Atom *copy = atom_deep_copy(a, candidate);
        Atom *test = atom_expr2(a, atom_symbol(a, "Equations"), term);
        if (!copy || !test) return NULL;
        row = atom_expr3(a, atom_symbol(a, "Conditional"), copy, test);
    } else if (!b->retry_constraints && at && at->kind == K_DISPATCH && at->code->head &&
        !at->arrows && atom_eq(at->call, goal) && next && next->kind == K_BIND &&
        !next->next && next->code->op == TM_LET && !atom_has_vars(next->code->pattern) &&
        relay_data(next->code->pattern) && next->code->children[2]->source->kind == ATOM_VAR) {
        Atom *name = scope_variable(a, next->code->children[2]->source, next->scope);
        Atom *candidate = bindings_apply_graph(&b->bindings, a, name);
        if (!candidate) return NULL;
        if (!relay_data(candidate)) return atom_symbol(a, "Protected");
        Atom *pattern = atom_deep_copy(a, next->code->pattern);
        Atom *value = atom_deep_copy(a, candidate);
        Atom *test = pattern ? atom_expr3(a, atom_symbol(a, "Matches"), pattern, term) : NULL;
        if (!test || !value) return NULL;
        row = atom_expr3(a, atom_symbol(a, "Conditional"), value, test);
    } else {
        row = residual_view(parent, b, term);
    }
    /* Preserve aliases within a row, not identities in the child or
     * between alternatives. The view carries no selection ticket. */
    return row ? open_variant(parent, &caller->bindings, row, false, relay_tagged(row, "Residual")) : NULL;
}

static Atom *relay_obligations(TmMachine *parent, TmBranch *caller, RelayWork *w) {
    Arena *a = &parent->arena;
    TmMachine *m = &w->machine;
    if (w->isolated) return atom_symbol(a, "protected");
    size_t count = 0;
    for (TmBranch *b = m->suspended; b; b = b->next) ++count;
    if (count > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **rows = count ? work(parent, count * sizeof *rows) : NULL;
    if (count && !rows) return NULL;
    size_t i = 0;
    for (TmBranch *b = m->suspended; b; b = b->next) {
        rows[i] = relay_obligation(parent, caller, m, b);
        if (!rows[i++]) return NULL;
    }
    return atom_expr(a, rows, count);
}

typedef struct {
    Arena *arena;
    const RelayWork *owner;
    Atom **items;
    CettaCount size, position;
    Atom *body;
} RelayChoiceView;

static bool relay_choice_item(RelayChoiceView *v, Atom *next, bool open) {
    if (v->position >= v->size) return false;
    Arena *a = v->arena;
    Atom *parts[] = {atom_symbol(a, "Ticket"), atom_int(a, (int64_t)v->owner->id),
        atom_int(a, (int64_t)v->owner->revision), atom_int(a, (int64_t)v->position)};
    Atom *ticket = atom_expr(a, parts, 4);
    Atom *view = next ? atom_deep_copy_mapped(a, next, inspect_leaf, NULL) :
        atom_symbol(a, "Continuation");
    if (!ticket || !view) return false;
    Atom *row = atom_expr3(a, atom_symbol(a, open ? "Open" : "InFlight"), ticket, view);
    if (!row) return false;
    v->items[v->position++] = row;
    return true;
}

static bool relay_choice_binding(void *context, Arena *scratch, Bindings *solution) {
    RelayChoiceView *v = context;
    Atom *next = bindings_apply_graph(solution, scratch, v->body);
    return next && relay_choice_item(v, next, false);
}

static Atom *relay_choices(TmMachine *parent, RelayWork *w) {
    TmMachine *m = &w->machine;
    RelayChoiceView view = {.arena = &parent->arena, .owner = w};
    if (!ready_count(m, &view.size) || view.size > SIZE_MAX / sizeof(Atom *)) return NULL;
    if (view.size && !(view.items = work(parent, view.size * sizeof *view.items))) return NULL;
    for (TmBranch *b = m->pending; b; b = b->next) {
        Atom *next = b->code ? b->code->source : b->value;
        if (!relay_choice_item(&view, next, editable(m, b))) return NULL;
        if (b->suffix) {
            view.body = b->suffix->body;
            if (!space_match_stream_visit(&b->suffix->stream, relay_choice_binding, &view)) return NULL;
        }
    }
    return view.position == view.size ? atom_expr(view.arena, view.items, view.size) : NULL;
}

static const char *relay_ticket_index(const RelayWork *w, Atom *ticket, uint64_t *index) {
    if (!relay_tagged(ticket, "Ticket") || ticket->expr.len != 4) return "invalid-ticket";
    Atom **fields = ticket->expr.elems;
    if (!relay_natural(fields[1]) || (uint64_t)fields[1]->ground.ival != w->id ||
        !relay_natural(fields[2]) || (uint64_t)fields[2]->ground.ival != w->revision ||
        !relay_natural(fields[3])) return "stale";
    *index = (uint64_t)fields[3]->ground.ival;
    return NULL;
}

/* A plan permutes pending occurrences. Validate the entire permutation
 * before touching any link, including links on branches with live frames.
 * The owner retains all continuations, bindings and waiting branches. */
static Atom *relay_order(TmMachine *parent, RelayWork *w, Atom *order) {
    Arena *a = &parent->arena;
    TmMachine *m = &w->machine;
    Atom *const *tickets;
    CettaExprLen count;
    if (order->expr.len != 2 || !atom_sequence_view(order->expr.elems[1], &tickets, &count) || !count)
        return atom_symbol(a, "invalid-order");
    if (!cetta_eval_episode_step(&parent->episode, count)) return NULL;
    CettaCount pending;
    if (!ready_count(m, &pending)) return NULL;
    if (pending != count) return atom_symbol(a, "invalid-order");
    size_t n = count;
    typedef struct { TmBranch *branch; size_t position; bool taken; } Slot;
    if (n > SIZE_MAX / sizeof(Slot)) return NULL;
    Slot *slots = work(parent, n * sizeof *slots);
    if (!slots) return NULL;
    bool unchanged = true;
    for (size_t i = 0; i < n; ++i) {
        uint64_t pos;
        const char *why = relay_ticket_index(w, tickets[i], &pos);
        if (why) return atom_symbol(a, why);
        if (pos >= n) return atom_symbol(a, "absent");
        if (slots[pos].taken) return atom_symbol(a, "duplicate");
        slots[pos].taken = true;
        slots[i].position = pos;
        unchanged &= pos == i;
    }
    Atom *answer = atom_symbol(a, "selected");
    if (!answer) return NULL;
    if (!unchanged) {
        if (!expose_selections(m)) return NULL;
        TmBranch *b = m->pending;
        for (size_t i = 0; i < n; ++i) {
            if (!b) return NULL;
            slots[i].branch = b;
            b = b->next;
        }
        if (b) return NULL;
        m->pending = slots[slots[0].position].branch;
        m->pending_tail = m->pending;
        for (size_t i = 1; i < n; ++i) {
            m->pending_tail->next = slots[slots[i].position].branch;
            m->pending_tail = m->pending_tail->next;
        }
        m->pending_tail->next = NULL;
        m->mixed = true;
    }
    ++w->revision;
    return answer;
}

/* Move a single unentered occurrence to the front. Only the chosen
 * occurrence and the head of the following segment need new frames.
 * The earlier segment keeps its original scan, clipped at the cut. */
static bool relay_promote_occurrence(TmMachine *m, TmBranch *base, CettaCount position) {
    TmReadSuffix *suffix = calloc(1, sizeof *suffix);
    if (!suffix) return false;
    if (!space_match_stream_suffix(&base->suffix->stream, position, &suffix->stream)) {
        free(suffix);
        return false;
    }
    suffix->body = base->suffix->body;
    TmBranch *focus;
    if (next_selection(m, base, suffix, &focus) != SPACE_MATCH_SCAN_OCCURRENCE) {
        release_read_suffix(suffix);
        return false;
    }
    SpaceMatchScanStep step = split_selection(m, focus);
    if (step != SPACE_MATCH_SCAN_OCCURRENCE && step != SPACE_MATCH_SCAN_END) {
        drop_branch(m, focus);
        return false;
    }
    if (position) space_match_stream_keep_first(&base->suffix->stream, position);
    else {
        release_read_suffix(base->suffix);
        base->suffix = NULL;
    }
    if (focus->next) {
        TmBranch *post = focus->next;
        post->next = base->next;
        base->next = post;
        if (m->pending_tail == base) m->pending_tail = post;
    }
    schedule(m, focus);
    return true;
}

static Atom *relay_choose(TmMachine *parent, RelayWork *w, Atom *ticket, Atom *body) {
    Arena *a = &parent->arena;
    TmMachine *m = &w->machine;
    if (!body && relay_tagged(ticket, "Order")) return relay_order(parent, w, ticket);
    uint64_t index;
    const char *why = relay_ticket_index(w, ticket, &index);
    if (why) return atom_symbol(a, why);
    TmBranch *before = NULL;
    TmBranch *chosen = m->pending;
    for (uint64_t left = index; left && chosen; --left) {
        if (chosen->suffix) {
            CettaCount extra;
            if (!space_match_stream_remaining(&chosen->suffix->stream, &extra)) return NULL;
            if (left <= extra) {
                if (body) return atom_symbol(a, "protected");
                Atom *answer = atom_symbol(a, "selected");
                if (!answer || !relay_promote_occurrence(m, chosen, left - 1)) return NULL;
                ++w->revision;
                return answer;
            }
            left -= extra;
        }
        before = chosen;
        chosen = chosen->next;
    }
    if (!chosen) return atom_symbol(a, "absent");
    if (body && (!editable(m, chosen) || !relay_data(body) || atom_has_vars(body) ||
                 !abt_scope_check(&m->program->binders, 0, body)))
        return atom_symbol(a, "protected");
    Atom *answer = atom_symbol(a, body ? "replaced" : "selected");
    if (!answer) return NULL;
    if (body) {
        Atom *owned = atom_deep_copy_single(&m->query.arena, body);
        TmCode *code = owned ? tm_compile(&m->query, owned) : NULL;
        if (!code) return NULL;
        chosen->code = code;
        chosen->scope = &m->empty_scope;
    } else if (before) {
        if (chosen->suffix) {
            SpaceMatchScanStep step = split_selection(m, chosen);
            if (step != SPACE_MATCH_SCAN_OCCURRENCE && step != SPACE_MATCH_SCAN_END) return NULL;
        }
        before->next = chosen->next;
        if (m->pending_tail == chosen) m->pending_tail = before;
        chosen->next = m->pending;
        m->pending = chosen;
        m->mixed = true;
    }
    ++w->revision;
    return answer;
}

/* A fork copies an exposed residual, never the source of the whole run.
 * Refuse interior continuations, outstanding inputs and shared need cells:
 * a projected expression cannot reconstruct any of those resources. */
static Atom *relay_fork(TmMachine *parent, RelayWork *w) {
    TmMachine *m = &w->machine;
    Arena *a = &parent->arena;
    if (!m->read_only || m->suspended || m->error || !m->pending || m->output.len)
        return atom_symbol(a, "protected");
    for (TmBranch *b = m->pending; b; b = b->next)
        if (!editable(m, b) || b->bindings.prime_ext || b->bindings.eq_len ||
            atom_has_vars(b->code->source) || !relay_data(b->code->source))
            return atom_symbol(a, "protected");
    Atom *handle = relay_work_new(parent, m->pending->code->source, false, w->module);
    RelayOwner *owner = handle ? cetta_native_handle_get_owned(parent->context, relay_work_kind,
                                                               handle) : NULL;
    if (!owner || !owner->work->machine.pending) return NULL;
    TmMachine *fork = &owner->work->machine;
    fork->fifo = m->fifo;
    TmBranch *first = fork->pending;
    first->code = tm_compile_in(&fork->query, m->pending->code->home, first->code->source);
    if (!first->code) return NULL;
    for (TmBranch *b = m->pending->next; b; b = b->next) {
        TmBranch *next = clone_branch(fork, fork->pending);
        Atom *owned = atom_deep_copy(&fork->query.arena, b->code->source);
        if (!next || !owned) return NULL;
        next->code = tm_compile_in(&fork->query, b->code->home, owned);
        if (!next->code) return NULL;
        fork->pending_tail->next = next;
        fork->pending_tail = next;
    }
    return handle;
}

#include "relay_checkpoint.inc"

/* A delay watches the variables remaining after substitution. A change
 * elsewhere is retained, but is not a reason to run this client again. */
static bool relay_still_waiting(void *context, const CettaDelayGoal *goal) {
    Bindings *updated = context;
    for (uint32_t i = 0; i < goal->var_len; ++i)
        if (bindings_lookup_value_id(updated, goal->vars[i]).skeleton) return false;
    return true;
}

/* The watch covers both sides after substitution. A fresh closed
 * assignment outside it changes the continuation, not the test.
 * A previously assigned key might reach the test through an alias. */
static bool relay_disjoint_packet(TmBranch *b, const TmCondition *inputs, size_t count) {
    for (size_t i = 0; i < count; ++i) {
        VarId key = inputs[i].left->var_id;
        if (cetta_delay_watches(b->delay, key) ||
            bindings_lookup_value_id(&b->bindings, key).skeleton) return false;
    }
    return cetta_delay_visit_live(b->delay, relay_still_waiting, &b->bindings);
}

/* Keep the equations and watches. Observing or waking the candidate
 * applies the new bindings. With mixed binders avoid capture now. */
static TmWake *relay_extend_wait(TmMachine *m, TmBranch *b,
                                const TmCondition *inputs, size_t count) {
    BindingsBuilder next;
    if (!bindings_builder_init(&next, &b->bindings)) return NULL;
    for (size_t i = count; i; --i) {
        if (!bindings_builder_add_var_fresh(&next, inputs[i-1].left, inputs[i-1].right)) {
            bindings_builder_free(&next);
            return NULL;
        }
    }
    TmWake *image = calloc(1, sizeof *image);
    if (!image) { bindings_builder_free(&next); return NULL; }
    bindings_builder_take(&next, &image->bindings);
    image->branch = b;
    image->status = 2;
    image->value = b->value;
    if (b->value && m->program->mixed.in_term_binders) {
        image->value = apply_bindings(m, &image->bindings, b->value);
        if (!image->value) { discard_wakes(image); return NULL; }
    }
    return image;
}

/* Private rows enter a count or a fold only when the collector closes.
 * Until then a tell must restrict them too, even rows returning constants:
 * the branch returning such a constant may have bound an input. */
typedef struct RelayBankUpdate {
    TmCollector *collector;
    AnswerBank bank;
    TmRowSupport support;
    struct RelayBankUpdate *next;
} RelayBankUpdate;

static void relay_finish_banks(RelayBankUpdate *updates, bool publish) {
    for (RelayBankUpdate *u = updates; u; u = u->next) {
        if (publish) {
            answer_bank_free(u->collector->answers);
            u->collector->answers = &u->bank;
            capture_set_free(&u->collector->support.names);
            u->collector->support = u->support;
        } else {
            capture_set_free(&u->support.names);
            answer_bank_free(&u->bank);
        }
    }
}

/* Collectors have not exported their rows or freshened their private
 * names yet. Preserve their original scopes and branch-local heaps.
 * An unresolved new equation must never count as a successful row. */
static int relay_stage_bank(TmMachine *parent, TmMachine *m, TmCollector *c,
                            const TmCondition *inputs, size_t count, RelayBankUpdate **updates) {
    AnswerBank *prior = c->answers;
    if (!c->support.unrestricted) {
        size_t k = 0;
        while (k < count && !capture_contains(&c->support.names, inputs[k].left->var_id)) ++k;
        if (k == count) return 1;
    }
    RelayBankUpdate *stage = NULL;
    for (CettaIndex i = 0; i < prior->len; ++i) {
        if (!cetta_eval_episode_step(&parent->episode, 1)) return -1;
        const AnswerRecord *row = answer_bank_get(prior, i);
        if (variant_instance_present(&row->variant)) return 0;
        bool fixed = !atom_has_vars(row->result) && !row->bindings.prime_ext &&
            bindings_logically_empty(&row->bindings);
        if (fixed && !stage) continue;
        if (!stage) {
            stage = work(m, sizeof *stage);
            if (!stage) return -1;
            stage->collector = c;
            stage->next = *updates;
            *updates = stage;
            answer_bank_init(&stage->bank);
            for (CettaIndex j = 0; j < i; ++j) {
                const AnswerRecord *kept = answer_bank_get(prior, j);
                if (!answer_bank_add(&stage->bank, kept->result, &kept->bindings, NULL, NULL))
                    return -1;
            }
        }
        if (fixed) {
            if (!answer_bank_add(&stage->bank, row->result, &row->bindings, NULL, NULL)) return -1;
            continue;
        }
        Bindings image;
        bindings_init(&image);
        int solved = refine_image(m, &row->bindings, &image, inputs, count);
        if (solved == 1) {
            int status = 1;
            Atom *value = contextual_normalize(m, &image, row->result, &status);
            if (!value) solved = status < 0 ? -1 : 2;
            else if (!include_row_support(&stage->support, value, &image) ||
                     !answer_bank_add(&stage->bank, value, &image, NULL, NULL)) solved = -1;
        }
        bindings_free(&image);
        if (solved < 0 || tm_capacity_failed()) return -1;
        if (solved == 2) return 0;
    }
    return 1;
}

/* A reply is an event for subscribers; a refinement restricts the whole
 * remaining frontier. No branch runs during the latter. In particular
 * it is not a loop of replies: the first would dequeue a shared waiter. */
static Atom *relay_refine(TmMachine *parent, RelayWork *w, Atom *pairs) {
    Arena *a = &parent->arena;
    TmMachine *m = &w->machine;
    if (!m->read_only || w->isolated || m->error || !m->input_scope)
        return atom_symbol(a, "protected");
    if (m->pending || m->output.len || !m->suspended)
        return atom_symbol(a, "not-waiting");
    for (TmCollector *c = m->collectors; c; c = c->next)
        if (c->closing) return atom_symbol(a, "protected");
    for (TmBranch *b = m->suspended; b; b = b->next)
        if (!b->delay || b->provider) return atom_symbol(a, "protected");
    Atom *const *items;
    CettaExprLen count;
    if (!atom_sequence_view(pairs, &items, &count) || !count || tm_handle_value(pairs) ||
        count > SIZE_MAX / sizeof(TmCondition)) return atom_symbol(a, "invalid-input");

    TmCondition *inputs = work(parent, count * sizeof *inputs);
    if (!inputs) return NULL;
    if (!ensure_entered_names(m)) return NULL;
    CettaVarMap keys;
    cetta_var_map_init(&keys);
    const char *reason = NULL;
    for (CettaExprIndex i = 0; i < count; ++i) {
        Atom *const *pair;
        CettaExprLen len;
        if (!cetta_eval_episode_step(&parent->episode, 1)) break;
        if (!atom_sequence_view(items[i], &pair, &len) || len != 2 ||
            pair[0]->kind != ATOM_VAR || atom_has_vars(pair[1]) || !relay_data(pair[1]) ||
            !abt_scope_check(&m->program->binders, 0, pair[1])) {
            reason = "invalid-input";
            break;
        }
        Atom *slot = scope_lookup(m->input_scope, pair[0]->var_id);
        if (!slot) slot = cetta_var_map_lookup(&m->entered_names, pair[0]->var_id);
        if (!slot) { reason = "outside-scope"; break; }
        if (cetta_var_map_lookup(&keys, slot->var_id)) { reason = "duplicate-input"; break; }
        if (!cetta_var_map_add(&keys, slot->var_id, slot)) break;
        inputs[i] = (TmCondition){slot, pair[1], false};
    }
    bool complete = keys.len == count;
    cetta_var_map_free(&keys);
    if (tm_capacity_failed()) return NULL;
    if (reason) return atom_symbol(a, reason);
    if (!complete) return NULL;
    bool plain = true;
    for (CettaExprIndex i = 0; i < count; ++i) {
        inputs[i].right = atom_deep_copy_single(&m->arena, inputs[i].right);
        if (!inputs[i].right) return NULL;
        if (atom_may_mention_binder(inputs[i].right) || atom_may_be_contextual(inputs[i].right))
            plain = false;
    }

    TmWake *parked = NULL, *ready = NULL, **tail = &ready;
    RelayBankUpdate *updates = NULL;
    int64_t counts[3] = {0};
    Atom *answer = NULL;
    for (TmCollector *c = m->collectors; c; c = c->next) {
        if (!c->caller || !c->answers->len) continue;
        int status = relay_stage_bank(parent, m, c, inputs, count, &updates);
        if (status < 1) {
            if (status == 0) answer = atom_symbol(a, "protected");
            goto declined;
        }
    }
    /* At a waiting cut all non-subscribers are parked callers (including
     * Empty arms). They must see the same inputs if their children fail. */
    for (TmBranch *b = m->branches; b; b = b->allocated_next) {
        if (b->delay) continue;
        if (!cetta_eval_episode_step(&parent->episode, 1)) goto declined;
        TmWake *image = stage_wake(m, b, inputs, count, false);
        if (!image) goto declined;
        image->next = parked;
        parked = image;
        if (image->status == 2) {
            answer = atom_symbol(a, "protected");
            goto declined;
        }
    }
    for (TmBranch *b = m->suspended; b; b = b->next) {
        if (!cetta_eval_episode_step(&parent->episode, 1)) goto declined;
        if (plain && b->retry_constraints && relay_disjoint_packet(b, inputs, count)) {
            TmWake *image = relay_extend_wait(m, b, inputs, count);
            if (!image) goto declined;
            image->next = parked;
            parked = image;
            ++counts[2];
            continue;
        }
        TmWake *image = stage_wake(m, b, inputs, count, false);
        if (!image) goto declined;
        if (image->status == 1 && !b->retry_constraints &&
            cetta_delay_visit_live(b->delay, relay_still_waiting, &image->bindings)) {
            image->next = parked;
            parked = image;
            ++counts[2];
            continue;
        }
        ++counts[image->status];
        *tail = image;
        tail = &image->next;
    }
    Atom *receipt[] = {atom_symbol(a, "Refined"), atom_int(a, counts[1]),
                       atom_int(a, counts[2]), atom_int(a, counts[0])};
    for (unsigned i = 0; i < 4; ++i) if (!receipt[i]) goto declined;
    answer = atom_expr(a, receipt, 4);
    if (!answer || tm_capacity_failed()) { answer = NULL; goto declined; }
    /* Install private rows and callers first: a candidate can close a
     * collector or release a caller. No fallible work after this point. */
    relay_finish_banks(updates, true);
    for (TmWake *p = parked; p; p = p->next) {
        if (p->status == 0) p->branch->code = &rejected_branch;
        else {
            bindings_replace(&p->branch->bindings, &p->bindings);
            p->branch->value = p->value;
        }
    }
    discard_wakes(parked);
    publish_wakes(m, ready);
    ++w->revision;
    return answer;

declined:
    relay_finish_banks(updates, false);
    discard_wakes(parked);
    discard_wakes(ready);
    return answer;
}

#include "relay_frontier.inc"

static bool relay_work_call(TmMachine *parent, TmBranch *branch, Atom *call, bool *handled) {
    Atom **xs = call->expr.elems;
    CettaExprLen n = call->expr.len;
    *handled = false;
    if (n < 2 || xs[0]->kind != ATOM_SYMBOL) return true;
    bool epoch = n == 2 && atom_symbol_current_id(xs[0]) == g_builtin_syms.work_source_epoch;
    bool after = (n == 3 || n == 4) && tm_named(xs[0], "work:after-change");
    if (epoch || after || (n == 3 && atom_symbol_current_id(xs[0]) == g_builtin_syms.work_source_status)) {
        *handled = true;
        if (parent->transaction || (after && (parent->read_only || branch->collector->caller))) {
            raise_error(parent, call, "ReadOnlyCollection");
            return true;
        }
        if (atom_has_vars(call)) return suspend_read(parent, branch, call);
        Atom *guard = n == 4 ? xs[3] : NULL;
        if (guard) {
            RelaySourceVisit visit = {parent, parent->space};
            const char *why = relay_source_denial(&visit, xs[1], guard);
            if (why) {
                branch->value = atom_symbol(&parent->arena, why);
                if (!branch->value) return false;
                branch->code = NULL;
                return true;
            }
        }
        RelayWorld *world = relay_world(parent, xs[1]);
        if (world && (parent->read_only || branch->collector->caller)) {
            raise_error(parent, call, "ReadOnlyCollection");
            return true;
        }
        Space *source = world ? world->space : knowledge_space(parent, xs[1]);
        if (!source) {
            raise_error(parent, call, "ExpectedKnowledgeSpace");
            return true;
        }
        SpaceReadToken version = space_read_token(source);
        Atom *observed = cetta_work_observe_source(&parent->arena, version, epoch ? NULL : xs[2],
                                                   xs[1], guard, after ? &branch->delay : NULL);
        if (!observed) return false;
        if (branch->delay) {
            suspend(parent, branch);
            return true;
        }
        TmCaptureSet none = {0};
        TmRead *reads = NULL;
        if (!prepare_read(parent, branch->collector, source, version, &none, NULL, &reads)) return false;
        publish_read(reads);
        branch->code = NULL;
        branch->value = observed;
        return true;
    }
    bool live = n == 2 && tm_named(xs[0], "work:live");
    bool watch = n == 4 && tm_named(xs[0], "work:watch");
    bool freeze = n == 2 && tm_named(xs[0], "work:freeze");
    bool restore = n == 2 && tm_named(xs[0], "work:restore");
    bool isolated = n == 3 && tm_named(xs[0], "module:search");
    bool proofs = tm_named(xs[0], "transform:frontier") &&
        (n == 3 || (n == 4 && (tm_named(xs[3], "Outcomes") || tm_named(xs[3], "Probes"))));
    bool fresh = isolated || live || (n == 2 && tm_named(xs[0], "search"));
    bool view = n == 2 && tm_named(xs[0], "work:view");
    bool obligations = n == 2 && tm_named(xs[0], "work:obligations");
    bool revalidate = n == 2 && tm_named(xs[0], "work:revalidate");
    bool fork = n == 2 && tm_named(xs[0], "work:fork");
    bool supply = n == 4 && tm_named(xs[0], "work:input");
    bool refine = n == 3 && tm_named(xs[0], "work:refine");
    bool choices = n == 2 && tm_named(xs[0], "work:choices");
    bool select = n == 3 && tm_named(xs[0], "work:select");
    bool replace = n == 4 && tm_named(xs[0], "work:replace");
    bool transfer = n == 2 && tm_named(xs[0], "work:transfer");
    bool cancel = n == 2 && tm_named(xs[0], "work:cancel");
    bool schedule = n == 3 && tm_named(xs[0], "work:schedule");
    bool take = (n == 3 || n == 4) && tm_named(xs[0], "take");
    if (!proofs && !fresh && !view && !obligations && !cancel && !schedule && !take && !transfer && !choices && !select && !replace &&
        !fork && !supply && !refine && !freeze && !restore && !revalidate && !watch) return true;
    *handled = true;
    Arena *a = &parent->arena;
    Atom *answer = NULL;
    if (!view && !choices && !obligations && (parent->read_only || branch->collector->caller || parent->transaction)) {
        raise_error(parent, call, "ReadOnlyCollection");
        return true;
    }
    if ((freeze || restore || proofs) && !relay_guest_allowed(parent)) return true;
    RelayProofOwner *reader = proofs || fresh || restore ? NULL :
        cetta_native_handle_get_owned(parent->context, relay_frontier_kind, xs[1]);
    if (proofs) {
        if (atom_has_vars(call)) return suspend_read(parent, branch, call);
        if (!relay_data(call) || xs[1]->kind != ATOM_GROUNDED || xs[1]->ground.gkind != GV_STRING ||
            !relay_natural(xs[2])) {
            raise_error(parent, call, "ExpectedProofSearch");
            return true;
        }
        CettaFrontierMode mode = n == 3 ? CETTA_FRONTIER_CLAIMS :
            tm_named(xs[3], "Probes") ? CETTA_FRONTIER_PROBES : CETTA_FRONTIER_OUTCOMES;
        TcalcProofStream *stream = cetta_tcalc_frontier_open(a, xs[1], (uint64_t)xs[2]->ground.ival,
                                                           mode, &answer);
        if (stream) answer = relay_proof_own(parent, stream);
    } else if (reader) {
        if (take && !relay_guest_allowed(parent)) return true;
        answer = relay_proof_operation(parent, reader, call);
        if (parent->error) return true;
    } else if (restore) {
        answer = relay_restore(parent, xs[1]);
        if (parent->episode.completion != CETTA_EVAL_COMPLETE) return true;
    } else if (fresh) {
        answer = relay_work_new(parent, xs[isolated ? 2 : 1], live, isolated ? xs[1] : NULL);
    } else {
        RelayOwner *owner = cetta_native_handle_get_owned(parent->context, relay_work_kind, xs[1]);
        if (!owner) {
            raise_error(parent, call, "ExpectedWorkOwner");
            return true;
        }
        RelayWork *w = owner->work;
        TmMachine *m = w ? &w->machine : NULL;
        const char *halt = NULL;
        RelayWatch guard;
        if (!w) answer = atom_symbol(a, "moved");
        else if (w->running) answer = atom_symbol(a, "busy");
        else if (w->cancelled) answer = atom_symbol(a, "cancelled");
        else if (cancel) {
            answer = atom_symbol(a, "cancelled");
            if (!answer) return false;
            w->cancelled = true;
            machine_dispose(m);
        } else if ((!w->isolated && (m->home != parent->space || m->registry != parent->registry)) ||
                   m->checkpoint.instance_id != space_instance_id(m->home)) {
            answer = atom_symbol(a, "invalidated");
        } else if (!take && w->watch_grant &&
                   (halt = relay_watch_resolve(parent, w->watch_grant, w->watch_ticket, &guard))) {
            answer = relay_interrupted(a, halt);
        } else if (watch) {
            answer = relay_watch(parent, w, xs[2], xs[3]);
        } else if (revalidate) {
            answer = relay_revalidate(parent, w);
            if (parent->episode.completion != CETTA_EVAL_COMPLETE) return true;
        } else if (!relay_reads_current(m)) answer = atom_symbol(a, "invalidated");
        else if (view) answer = relay_work_view(a, w);
        else if (obligations) answer = relay_obligations(parent, branch, w);
        else if (transfer) answer = relay_handoff(parent, owner);
        else if (choices) answer = relay_choices(parent, w);
        /* Fork and restore create independent owners without a live grant. */
        else if ((freeze || fork) && w->watch_grant) answer = atom_symbol(a, "protected");
        else if (freeze) answer = relay_freeze(parent, w);
        else if (fork) answer = relay_fork(parent, w);
        else if (w->revision >= INT64_MAX) return false;
        else if (refine) answer = relay_refine(parent, w, xs[2]);
        else if (select || replace) answer = relay_choose(parent, w, xs[2], replace ? xs[3] : NULL);
        else if (supply && w->isolated && (!relay_data(xs[2]) || !relay_data(xs[3])))
            answer = atom_symbol(a, "protected");
        else if (supply) {
            size_t woken = 0;
            if (!wake_input(m, xs[2], xs[3], &woken)) return false;
            if (woken) ++w->revision;
            answer = atom_int(a, (int64_t)woken);
        } else if (schedule) {
            ++w->revision;
            if (!tm_named(xs[2], "fifo") && !tm_named(xs[2], "dfs")) {
                raise_error(parent, call, "ExpectedSchedule");
                return true;
            }
            m->fifo = tm_named(xs[2], "fifo");
            answer = xs[2];
        } else {
            bool tagged = n == 4 && relay_tagged(xs[3], "Dispatches");
            bool tree = tagged && xs[3]->expr.len == 3 && tm_named(xs[3]->expr.elems[1], "tree");
            bool slice = tagged && (xs[3]->expr.len == 2 || tree);
            Atom *limit = n == 4 ? (slice ? xs[3]->expr.elems[tree ? 2 : 1] : xs[3]) : NULL;
            if (!relay_natural(xs[2]) || (limit && (!relay_natural(limit) ||
                                                   (!slice && limit->ground.ival > INT_MAX)))) {
                raise_error(parent, call, "ExpectedWorkBudget");
                return true;
            }
            RelayPull pull = {.count = (CettaIndex)xs[2]->ground.ival,
                              .fuel = limit && !slice ? (int)limit->ground.ival : -1,
                              .dispatches = slice ? (uint64_t)limit->ground.ival : UINT64_MAX,
                              .tree = tree};
            if (parent->tree_visit || parent->watches) {
                RelayPull *parked = work(parent, sizeof *parked);
                if (!parked) return false;
                pull.handle = xs[1];
                pull.revision = ++w->revision;
                *parked = pull;
                branch->pull = parked;
                branch->code = NULL;
                branch->value = NULL;
                return true;
            }
            ++w->revision;
            answer = relay_page(parent, w, &pull);
        }
    }
    if (!answer) return false;
    branch->code = NULL;
    branch->value = answer;
    return true;
}

/* C embedding and Relay pages share the same resumable machine. The
 * physical allowance here counts dispatches; the semantic purse is
 * cumulative across host entries and includes nested checking. */
struct TmMachine *cetta_relay_open(CettaLibraryContext *ctx, Space *s, Registry *r,
                                   Atom *source, Atom *exports, bool ready) {
    CETTA_SCOPED_WORLD(transition);
    struct CettaTmettaRuntime *runtime = tm_runtime(ctx);
    if (!runtime || pthread_mutex_lock(&runtime->mutex)) return NULL;
    TmMachine *m = calloc(1, sizeof *m);
    if (m && machine_start(m, ctx, s, r, source, NULL, NULL, false,
                           exports ? TM_WITH_BINDINGS : TM_VALUES_ONLY, NULL)) {
        m->checkpoint = space_read_token(s);
        m->fifo = true;
        if (ready && m->pending) m->ready_call = m->pending->code;
        m->exports = exports;
    } else if (m) {
        frontier_free(m);
        m = NULL;
    }
    pthread_mutex_unlock(&runtime->mutex);
    return m;
}

void cetta_relay_close(struct TmMachine *m) {
    if (m) frontier_free(m);
}

/* Only the caller's variables cross the boundary. An internal rule slot
 * with the same spelling is not evidence about the caller's pattern. */
static Atom *relay_export_bindings(TmMachine *m, Arena *a, const AnswerRecord *record) {
    Bindings visible;
    bindings_init(&visible);
    bool ok = true;
    if (m->exports && record) {
        for (CettaExprIndex i = 0; i < m->exports->expr.len; ++i) {
            Atom *name = m->exports->expr.elems[i];
            Atom *slot = scope_lookup(m->input_scope, name->var_id);
            if (!slot) continue;
            Atom *image = bindings_apply_graph((Bindings *)&record->bindings, a, slot);
            if (!image) { ok = false; break; }
            if (!atom_eq(image, slot) && !bindings_add_var(&visible, name, image)) {
                ok = false;
                break;
            }
        }
    }
    Atom *capture = ok ? bindings_capture_value(a, &visible) : NULL;
    bindings_free(&visible);
    return capture;
}

CettaEvalQueryStep cetta_relay_advance(struct TmMachine *m, Arena *arena, CettaEvalEpisode *episode,
                                       uint64_t allowance, EvalOutcome *out,
                                       CettaEvalQueryAnswer *packet, uint64_t *transitions) {
    if (!allowance) return CETTA_QUERY_PAUSED;
    CETTA_SCOPED_WORLD(transition);
    struct CettaTmettaRuntime *runtime = tm_world(m);
    if (!runtime || pthread_mutex_lock(&runtime->mutex)) {
        episode->completion = CETTA_EVAL_INCOMPLETE_HOST_FAILURE;
        return CETTA_QUERY_STOPPED;
    }
    CettaEvalQueryStep result = CETTA_QUERY_STOPPED;
    if (m->checkpoint.instance_id != space_instance_id(m->home)) goto invalidated;
    for (TmCollector *it = m->collectors; it; it = it->next)
        if ((it->caller || it->closing) && !collection_current(m, it)) goto invalidated;
    m->episode = *episode;
    machine_advance(m, 1, allowance, transitions);
    *episode = m->episode;
    if (episode->completion != CETTA_EVAL_COMPLETE) goto done;
    AnswerBank *answers = &m->output;
    const AnswerRecord *record = answer_bank_get(answers, 0);
    if (m->error || record) {
        Atom *value = record ? bindings_apply_graph((Bindings *)&record->bindings, arena,
                                                    record->result) : m->error;
        Atom *copy = value ? atom_deep_copy(arena, value) : NULL;
        if (packet) {
            packet->kind = CETTA_CALL_VALUE;
            packet->bindings = relay_export_bindings(m, arena, record);
        }
        if (!copy || (packet && !packet->bindings)) goto capacity;
        result_set_add(&out->results, copy);
        if (!out->results.len) goto capacity;
        if (m->error) {
            m->error = NULL;
            m->pending = m->pending_tail = m->suspended = NULL;
        }
        answer_bank_free(answers);
        answer_bank_init(answers);
        result = CETTA_QUERY_ANSWER;
    } else if (m->pending) result = CETTA_QUERY_PAUSED;
    else if (m->suspended) episode->completion = CETTA_EVAL_INCOMPLETE_SUSPENDED;
    else result = CETTA_QUERY_EXHAUSTED;
    goto done;
invalidated:
    episode->completion = CETTA_EVAL_INCOMPLETE_INVALIDATED;
    goto done;
capacity:
    episode->completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
done:
    pthread_mutex_unlock(&runtime->mutex);
    return result;
}
