/* Paged computations use the same machine and occurrence queue as a
 * top-level evaluation. A view is data; only a retained owner can advance
 * the queue. The surrounding world and engine locks guard all operations. */

typedef struct {
    TmMachine machine;
    Arena capsule;
    Atom *module;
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

static bool relay_names_current(TmMachine *m) {
    for (TmNameRead *r = m->names_read; r; r = r->next)
        if ((uintptr_t)registry_lookup_id(m->registry, r->key) != r->identity) return false;
    return true;
}

static bool relay_reads_current(TmMachine *m) {
    return !m->retain_reads || (space_read_token_matches_live_space(m->checkpoint, m->home) &&
        collection_current(m, &m->root) && relay_names_current(m));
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
        for (const TmReadKey *key = read->keys; key; key = key->next)
            if (!cetta_eval_episode_step(&parent->episode, 1) ||
                (rigid ? flat_read_refutes(m, key->pattern, added, NULL) != 1 :
                 can_meet(m, key->pattern, added))) return false;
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
        !relay_names_current(m)) goto invalid;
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
    int64_t ready = 0, waiting = 0;
    for (TmBranch *b = m->pending; b; b = b->next) ++ready;
    for (TmBranch *b = m->suspended; b; b = b->next) ++waiting;
    Atom *fields[] = {atom_symbol(arena, "Frontier"), atom_int(arena, (int64_t)w->delivered),
        atom_int(arena, ready), atom_int(arena, waiting),
        atom_symbol(arena, m->fifo ? "fifo" : "dfs"), atom_int(arena, (int64_t)w->steps)};
    for (size_t i = 0; i < 6; ++i) if (!fields[i]) return NULL;
    return atom_expr(arena, fields, 6);
}

/* Drain only after the entire page is constructed. On allocation refusal
 * these answers still belong to the child; no step is replayed. */
static Atom *relay_page(TmMachine *parent, RelayWork *w, CettaIndex count, int fuel) {
    TmMachine *child = &w->machine;
    Arena *a = &parent->arena;
    for (TmCollector *it = child->collectors; it; it = it->next) {
        if ((it->caller || it->closing) && !collection_current(child, it))
            return atom_symbol(a, "invalidated");
    }
    child->episode = cetta_eval_episode_begin(&parent->episode, fuel);
    if (!child->episode.budget_limited) {
        child->episode.budget_limited = true;
        child->episode.budget_initial = child->episode.budget_remaining = UINT64_MAX;
    }
    w->running = true;
    machine_run_to(child, UINT64_MAX - w->first < count ? UINT64_MAX : w->first + count);
    w->running = false;
    w->steps += child->episode.steps_spent;
    CettaEvalCompletion end = child->episode.completion;
    /* A local pause is a value. Interruption by the caller is not. */
    if (end == CETTA_EVAL_INCOMPLETE_FUEL && fuel >= 0 &&
        child->episode.budget_initial == (uint64_t)fuel) {
        child->episode.completion = CETTA_EVAL_COMPLETE;
    }
    if (cetta_eval_episode_end(&child->episode) != CETTA_EVAL_COMPLETE) return NULL;
    AnswerBank *bank = &child->root.answers;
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
    } else {
        status = atom_symbol(a, end == CETTA_EVAL_INCOMPLETE_FUEL ? "paused" :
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
    return b->collector == &m->root && !b->provider && !b->continuation && !b->producer &&
        !b->census && !b->delay && !b->residual && !b->retry_constraints && b->code;
}

static Atom *relay_choices(TmMachine *parent, RelayWork *w) {
    Arena *a = &parent->arena;
    TmMachine *m = &w->machine;
    size_t n = 0;
    for (TmBranch *b = m->pending; b; b = b->next) ++n;
    if (n > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **xs = n ? work(parent, n * sizeof *xs) : NULL;
    if (n && !xs) return NULL;
    size_t i = 0;
    for (TmBranch *b = m->pending; b; b = b->next, ++i) {
        Atom *parts[] = {atom_symbol(a, "Ticket"), atom_int(a, (int64_t)w->id),
            atom_int(a, (int64_t)w->revision), atom_int(a, (int64_t)i)};
        Atom *ticket = atom_expr(a, parts, 4);
        Atom *next = b->code ? b->code->source : b->value;
        Atom *view = next ? atom_deep_copy_mapped(a, next, inspect_leaf, NULL) :
            atom_symbol(a, "Continuation");
        if (!ticket || !view) return NULL;
        xs[i] = atom_expr3(a, atom_symbol(a, editable(m, b) ? "Open" : "InFlight"),
                           ticket, view);
        if (!xs[i]) return NULL;
    }
    return atom_expr(a, xs, n);
}

static Atom *relay_choose(TmMachine *parent, RelayWork *w, Atom *ticket, Atom *body) {
    Arena *a = &parent->arena;
    TmMachine *m = &w->machine;
    if (ticket->kind != ATOM_EXPR || ticket->expr.len != 4 ||
        !tm_named(ticket->expr.elems[0], "Ticket")) return atom_symbol(a, "invalid-ticket");
    Atom **fields = ticket->expr.elems;
    if (!relay_natural(fields[1]) || (uint64_t)fields[1]->ground.ival != w->id ||
        !relay_natural(fields[2]) || (uint64_t)fields[2]->ground.ival != w->revision ||
        !relay_natural(fields[3])) return atom_symbol(a, "stale");
    TmBranch *before = NULL;
    TmBranch *chosen = m->pending;
    for (int64_t left = fields[3]->ground.ival; left && chosen; --left) {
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
        before->next = chosen->next;
        if (m->pending_tail == chosen) m->pending_tail = before;
        chosen->next = m->pending;
        m->pending = chosen;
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
    if (!m->read_only || m->suspended || m->error || !m->pending || m->root.answers.len)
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

static bool relay_work_call(TmMachine *parent, TmBranch *branch, Atom *call, bool *handled) {
    Atom **xs = call->expr.elems;
    CettaExprLen n = call->expr.len;
    *handled = false;
    if (n < 2 || xs[0]->kind != ATOM_SYMBOL) return true;
    bool live = n == 2 && tm_named(xs[0], "work:live");
    bool freeze = n == 2 && tm_named(xs[0], "work:freeze");
    bool restore = n == 2 && tm_named(xs[0], "work:restore");
    bool isolated = n == 3 && tm_named(xs[0], "module:search");
    bool fresh = isolated || live || (n == 2 && tm_named(xs[0], "search"));
    bool view = n == 2 && tm_named(xs[0], "work:view");
    bool revalidate = n == 2 && tm_named(xs[0], "work:revalidate");
    bool fork = n == 2 && tm_named(xs[0], "work:fork");
    bool supply = n == 4 && tm_named(xs[0], "work:input");
    bool choices = n == 2 && tm_named(xs[0], "work:choices");
    bool select = n == 3 && tm_named(xs[0], "work:select");
    bool replace = n == 4 && tm_named(xs[0], "work:replace");
    bool transfer = n == 2 && tm_named(xs[0], "work:transfer");
    bool cancel = n == 2 && tm_named(xs[0], "work:cancel");
    bool schedule = n == 3 && tm_named(xs[0], "work:schedule");
    bool take = (n == 3 || n == 4) && tm_named(xs[0], "take");
    if (!fresh && !view && !cancel && !schedule && !take && !transfer && !choices && !select && !replace &&
        !fork && !supply && !freeze && !restore && !revalidate) return true;
    *handled = true;
    Arena *a = &parent->arena;
    Atom *answer = NULL;
    if (!view && !choices && (parent->read_only || branch->collector->caller || parent->transaction)) {
        raise_error(parent, call, "ReadOnlyCollection");
        return true;
    }
    if ((freeze || restore) && !relay_guest_allowed(parent)) return true;
    if (restore) {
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
        } else if (revalidate) {
            answer = relay_revalidate(parent, w);
            if (parent->episode.completion != CETTA_EVAL_COMPLETE) return true;
        } else if (!relay_reads_current(m)) answer = atom_symbol(a, "invalidated");
        else if (view) answer = relay_work_view(a, w);
        else if (transfer) answer = relay_handoff(parent, owner);
        else if (choices) answer = relay_choices(parent, w);
        else if (freeze) answer = relay_freeze(parent, w);
        else if (fork) answer = relay_fork(parent, w);
        else if (w->revision >= INT64_MAX) return false;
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
            if (!relay_natural(xs[2]) || (n == 4 && (!relay_natural(xs[3]) ||
                                                      xs[3]->ground.ival > INT_MAX))) {
                raise_error(parent, call, "ExpectedWorkBudget");
                return true;
            }
            ++w->revision;
            answer = relay_page(parent, w, (CettaIndex)xs[2]->ground.ival,
                                n == 4 ? (int)xs[3]->ground.ival : -1);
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
    AnswerBank *answers = &m->root.answers;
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
