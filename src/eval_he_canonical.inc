/* HE's interpretation policy over owned call, argument and return frames.
 * The source interpreter supplies control and native leaves; an authored
 * argument or equation body is a saved task, rather than a nested C call. */
typedef enum {
    HE_CANONICAL_BIND,
    HE_CANONICAL_EVALUATE,
    HE_CANONICAL_CALL,
    HE_CANONICAL_CALLER,
    HE_CANONICAL_DISPATCH,
    HE_CANONICAL_ARGUMENTS,
    HE_CANONICAL_TUPLE,
    HE_CANONICAL_RESULT,
    HE_CANONICAL_CONTROL,
    HE_CANONICAL_PATTERN,
    HE_CANONICAL_INSTRUCTION,
    HE_CANONICAL_MATCH,
    HE_CANONICAL_CAPTURE,
    HE_CANONICAL_SPACE,
    HE_CANONICAL_STATE,
    HE_CANONICAL_RETURN_CONTEXT,
    HE_CANONICAL_PROVIDER,
    HE_CANONICAL_READER,
} HeCanonicalKind;

typedef struct {
    Atom *op;
    Atom **source;
    Atom **types;
    Atom **prefix;
    CettaExprLen len;
    EvalGcRootFrame root;
} HeCanonicalRegisters;

/* A run of relay frames delivers into one buffer: the target of the run's
 * first relay. A relay is a frame whose only work after its children is to
 * publish their results; it remembers where its range of that buffer starts
 * and does at its pop only what the range's items need. Positions of the
 * items that are not plain are kept as they arrive, so a plain answer costs
 * the same however many relays it passes. */
typedef struct HeDelivery {
    OutcomeSet *set;
    CettaCount classified;
    CettaCount *odd;
    bool *special;
    size_t odd_len;
    size_t odd_cap;
} HeDelivery;

/* Argument and tuple machines: only their frames carry this state. */
typedef union {
    InterpretFunctionArgsFrame argument;
    InterpretTupleFrame tuple;
} HeCanonicalArgumentState;

typedef struct {
    CettaCount seen;
    bool nonempty, success, finished;
} HeCanonicalFrontier;

typedef struct {
    CettaEvaluatorOptions options;
    uint32_t depth;
    bool demand_present;
    CettaObservationDemand demand;
} HeCanonicalDynamic;

typedef struct HeCanonicalFrame {
    CettaOwnedFrameLink link;
    HeCanonicalKind kind;
    unsigned phase;
    CettaControlOperationPlan control;
    Space *space;
    Arena *arena;
    Atom *atom;
    Atom *type;
    Atom *live[4];
    /* he-dtt: how many unknown values the checker had made when this call's
     * typing began, its head's included (space_he_dtt_unknowns_made). */
    uint64_t dtt_since;
    Bindings env;
    OutcomeSet *target;
    int fuel;
    bool preserve_bindings;
    bool tuple_branch;
    bool typed;
    /* A control frame's if condition was evaluated at its formal
     * (he_if_condition_formal), which cast each answer. */
    bool condition_cast;
    bool selected;
    bool has_functions;
    bool has_non_functions;
    bool query_closed;
    CettaCount index;
    CettaCount head_index;
    CettaCount path_index;
    /* Persistent MAM lexical place scope inherited from enclosing let, let*,
     * and case frames (0 = empty).  Reset to 0 on callee equation-body entry. */
    CettaMamPlaceScope place_scope;
    /* Current binding index when HE_CANONICAL_CONTROL drives let* directly. */
    CettaExprIndex let_star_index;
    /* Shared MAM Region 2 context-strengthening hoist cache on branching let*
     * frames: 0=uninitialized, 1=probing, 2=cached (value in live[1]),
     * 3=disabled. */
    uint8_t hoist_state;
    bool hoist_active;
    uint64_t hoist_epoch;
    uint64_t hoist_impure_clock;
    struct HeCanonicalFrame *hoist_parent;
    Atom **types;
    uint32_t type_count;
    EvalGcRootFrame lexical_root;
    EvalGcRootFrame child_root;
    EvalGcRootFrame work_root;
    EvalGcRootFrame type_root;
    HeCanonicalRegisters *registers;
    bool owns_registers;
    HeCanonicalArgumentState *argument_state;
    bool argument_initialized;
    bool tuple_initialized;
    MettaEvalDepthGuard evaluation_depth;
    EvalObservationDemandGuard observation;
    Space **match_spaces;
    bool sourced_match;
    /* A chain of more than two legs planned on a certificate: each solution's
     * body is shown pure before it runs. */
    bool match_certifying;
    /* The certificate failed once: the chain runs on the source schedule. */
    bool match_uncertified;
    /* A one-pattern match reads its solutions through a scan, one solution each time
     * a body is reached; NULL when its solutions were read at once. */
    MatchScanState *match_scan;
    DeferredSpaceSet deferred_spaces;
    CettaOwnedFrameStack instructions;
    CettaEvaluatorOptions *saved_options;
    HeDelivery *delivery;
    CettaCount range_start;
    bool owns_delivery;
    bool relay_redirected;
    bool relay_finished;
    bool env_settled_above;
    struct HeCanonicalFrame *target_owner;
    HeCanonicalFrontier child_frontier, paths_frontier;
    bool active;
    bool delivery_pending;
    /* The frame has started its last child, a call in tail position; all
     * that remains is to publish that child's answers. */
    bool tail_waiting;
    /* Publish as a call whose call atom and types are ground would: an
     * answer keeps only the bindings its value and goals reach. Set when
     * this frame took over such a call's publication (he_last_call). */
    bool publish_closed;
    /* The frame lifts a nested computation's answers (metta): the
     * computation's no-answer marker is not one of them.  Plain answers
     * are delivered as any caller's; a range holding the marker is
     * published through the frame, which drops it. */
    bool lift_answers;
    /* A call's delivery whose declared result type is a variable standing
     * for Expression (HE-fixed #1167): the body is evaluated with no result
     * demand, and Expression is demanded of each answer as written once the
     * answers are complete, so the frame keeps them until it finishes. */
    bool answers_as_expression;
    struct HeCanonicalFrame *delivery_owner;
    HeCanonicalDynamic *saved_context;
    CettaOwnedExecution *provider;
    /* These buffers keep their empty, inline representation between
     * activations. Only the header above needs resetting on reuse. */
    OutcomeSet child;
    OutcomeSet work;
    OutcomeSet paths;
} HeCanonicalFrame;

/* Unified MAM lexical place store for HE canonical let / let* / case / if
 * (native/mam/cetta_mam_place_env.h).  CettaMamPlace.syntax holds a dense
 * index into GC-rooted `roots[2*idx]` (var) and `roots[2*idx+1]` (val), so
 * arena collections relocate bound values without invalidating any scope. */
typedef struct {
    CettaMamPlaceEnv env;
    Atom **roots;
    VarId *root_vars;
    uint32_t count;
    uint32_t cap;
    VarId *var_ids;
    uint32_t var_len;
    uint32_t var_cap;
    CettaVarIndex var_index;
    bool has_epoch;
    bool uniform_epoch;
    CettaFrameIdentity common_epoch;
    bool active;
} HeCanonicalPlaceStore;

static _Thread_local HeCanonicalPlaceStore g_he_place_pool;

typedef struct {
    CettaOwnedFrameStack stack;
    /* Popped frames, kept for the next push of this run. */
    void *free_frames;
    OutcomeSet *root_target;
    Arena *arena;
    ArenaMark gc_anchor;
    size_t gc_anchor_bytes;
    size_t gc_survivor_floor_bytes;
    size_t gc_fast_threshold;
    bool gc_threshold_ready;
    bool retained;
    HeCanonicalPlaceStore *places;
    HeCanonicalPlaceStore local_places;
    EvalGcRootFrame place_gc_frame;
    bool place_gc_linked;
} HeCanonicalDriver;

static __thread HeCanonicalDriver *g_he_canonical_driver;

static inline void he_canonical_place_sync_gc(HeCanonicalDriver *driver) {
    if (driver && driver->place_gc_linked && driver->places) {
        driver->place_gc_frame.payload.outcome_continuation.live_atoms =
            (CettaEvalGcAtomSpan){driver->places->roots,
                                  (size_t)driver->places->count};
    }
}

static void he_canonical_place_driver_begin(HeCanonicalDriver *driver) {
    eval_gc_root_frame_enter_outcome_continuation(
        &driver->place_gc_frame, NULL, 0u, NULL, NULL);
    driver->place_gc_linked = true;
}

static HeCanonicalPlaceStore *he_canonical_place_ensure(
    HeCanonicalDriver *driver) {
    if (!driver || !driver->place_gc_linked)
        return NULL;
    if (driver->places)
        return driver->places;
    HeCanonicalPlaceStore *st = NULL;
    if (!g_he_place_pool.active) {
        st = &g_he_place_pool;
        st->active = true;
        st->env.index_names = true;
        st->uniform_epoch = true;
    } else {
        st = &driver->local_places;
        memset(st, 0, sizeof(*st));
        st->env.index_names = true;
        st->uniform_epoch = true;
        cetta_var_index_init(&st->var_index);
    }
    driver->places = st;
    return st;
}

static void he_canonical_place_driver_end(HeCanonicalDriver *driver) {
    if (!driver)
        return;
    if (driver->place_gc_linked) {
        eval_gc_root_frame_leave(&driver->place_gc_frame);
        driver->place_gc_linked = false;
    }
    HeCanonicalPlaceStore *st = driver->places;
    if (!st)
        return;
    driver->places = NULL;
    if (st == &g_he_place_pool) {
        if (st->env.used != 0u)
            cetta_mam_place_env_reset(&st->env);
        st->count = 0u;
        st->has_epoch = false;
        st->uniform_epoch = true;
        st->common_epoch = CETTA_FRAME_IDENTITY_NONE;
        if (st->var_len != 0u) {
            cetta_var_index_free(&st->var_index);
            cetta_var_index_init(&st->var_index);
            st->var_len = 0u;
        }
        st->active = false;
    } else {
        cetta_mam_place_env_free(&st->env);
        cetta_var_index_free(&st->var_index);
        free(st->roots);
        free(st->root_vars);
        free(st->var_ids);
        memset(st, 0, sizeof(*st));
    }
}

static bool he_canonical_place_var_key_intern(HeCanonicalPlaceStore *st,
                                              VarId id, uint64_t *key_out) {
    size_t pos = cetta_var_index_find_records(
        &st->var_index, st->var_ids, sizeof(*st->var_ids), st->var_len, id);
    if (pos != SIZE_MAX) {
        *key_out = (uint64_t)pos;
        return true;
    }
    if (st->var_len == st->var_cap) {
        uint32_t next = st->var_cap ? st->var_cap * 2u : 32u;
        if (next <= st->var_cap)
            return false;
        VarId *grown = cetta_fallible_realloc(
            st->var_ids, (size_t)next * sizeof(*grown));
        if (!grown)
            return false;
        st->var_ids = grown;
        st->var_cap = next;
    }
    uint32_t idx = st->var_len;
    st->var_ids[idx] = id;
    if (!cetta_var_index_note_records(
            &st->var_index, st->var_ids, sizeof(*st->var_ids),
            st->var_len + 1u))
        return false;
    st->var_len++;
    *key_out = (uint64_t)idx;
    return true;
}

static bool he_canonical_place_var_key_find(const HeCanonicalPlaceStore *st,
                                            VarId id, uint64_t *key_out) {
    if (st->uniform_epoch) {
        if (!st->has_epoch || !cetta_frame_identity_eq(id.epoch, st->common_epoch))
            return false;
        *key_out = id.base;
        return true;
    }
    size_t pos = cetta_var_index_find_records(
        &st->var_index, st->var_ids, sizeof(*st->var_ids), st->var_len, id);
    if (pos == SIZE_MAX)
        return false;
    *key_out = (uint64_t)pos;
    return true;
}

static bool he_canonical_place_switch_multi_epoch(HeCanonicalPlaceStore *st) {
    st->uniform_epoch = false;
    cetta_var_index_free(&st->var_index);
    cetta_var_index_init(&st->var_index);
    st->var_len = 0u;
    if (st->env.names)
        memset(st->env.names, 0, st->env.capacity * sizeof(*st->env.names));
    for (uint32_t row = 1u; row <= st->env.used; row++) {
        CettaMamPlaceFrame *fr = &st->env.frames[row - 1u];
        uint32_t ridx = (uint32_t)fr->value.syntax;
        VarId vid = st->root_vars[ridx];
        uint64_t key = 0u;
        if (!he_canonical_place_var_key_intern(st, vid, &key))
            return false;
        fr->key = key;
        if (st->env.names)
            cetta_mam_place_link(&st->env, row, key);
    }
    return true;
}

static bool he_canonical_place_bind_id(HeCanonicalDriver *driver,
                                       CettaMamPlaceScope outer,
                                       VarId id, Atom *val_atom,
                                       CettaMamPlaceScope *out) {
    if (var_id_is_none(id) || !val_atom)
        return false;
    HeCanonicalPlaceStore *st = he_canonical_place_ensure(driver);
    if (!st)
        return false;
    uint64_t key = 0u;
    if (st->uniform_epoch) {
        if (!st->has_epoch) {
            st->has_epoch = true;
            st->common_epoch = id.epoch;
            key = id.base;
        } else if (cetta_frame_identity_eq(id.epoch, st->common_epoch)) {
            key = id.base;
        } else {
            if (!he_canonical_place_switch_multi_epoch(st) ||
                !he_canonical_place_var_key_intern(st, id, &key))
                return false;
        }
    } else if (!he_canonical_place_var_key_intern(st, id, &key)) {
        return false;
    }
    if (st->count == st->cap) {
        uint32_t next = st->cap ? st->cap * 2u : 32u;
        if (next <= st->cap || next > UINT32_MAX / 2u)
            return false;
        Atom **grown = cetta_fallible_realloc(
            st->roots, (size_t)next * sizeof(*grown));
        if (!grown)
            return false;
        st->roots = grown;
        VarId *grown_vars = cetta_fallible_realloc(
            st->root_vars, (size_t)next * sizeof(*grown_vars));
        if (!grown_vars)
            return false;
        st->root_vars = grown_vars;
        st->cap = next;
    }
    uint32_t idx = st->count;
    st->roots[idx] = val_atom;
    st->root_vars[idx] = id;
    st->count = idx + 1u;
    he_canonical_place_sync_gc(driver);
    CettaMamPlace place = {.syntax = (uint64_t)idx, .context = 0u};
    if (!cetta_mam_place_extend(&st->env, outer, key, place, out)) {
        st->count = idx;
        he_canonical_place_sync_gc(driver);
        return false;
    }
    return true;
}

static bool he_canonical_place_bind_one(HeCanonicalDriver *driver,
                                        CettaMamPlaceScope outer,
                                        Atom *var_atom, Atom *val_atom,
                                        CettaMamPlaceScope *out) {
    if (!var_atom || var_atom->kind != ATOM_VAR)
        return false;
    return he_canonical_place_bind_id(driver, outer, var_atom->var_id,
                                      val_atom, out);
}

static bool he_canonical_place_bind_from_bindings(HeCanonicalDriver *driver,
                                                  CettaMamPlaceScope outer,
                                                  const Bindings *b,
                                                  CettaMamPlaceScope *out) {
    CettaMamPlaceScope scope = outer;
    if (b) {
        if (b->eq_len != 0u || b->owners || bindings_prime_present(b))
            return false;
        BindingsIterator check = {.bindings = b};
        Binding e;
        while (bindings_iterator_next(&check, &e)) {
            if (var_id_is_none(e.var_id) ||
                !e.value.skeleton || binding_value_is_contextual(e.value) ||
                e.value.skeleton->kind == ATOM_VAR ||
                atom_has_vars(e.value.skeleton))
                return false;
        }
        BindingsIterator bind = {.bindings = b};
        while (bindings_iterator_next(&bind, &e)) {
            if (!he_canonical_place_bind_id(
                    driver, scope, e.var_id, e.value.skeleton, &scope))
                return false;
        }
    }
    *out = scope;
    return true;
}

static inline Atom *he_canonical_place_lookup(const HeCanonicalDriver *driver,
                                              CettaMamPlaceScope scope,
                                              VarId id) {
    if (!scope || !driver || !driver->places || driver->places->env.used == 0u)
        return NULL;
    const HeCanonicalPlaceStore *st = driver->places;
    uint64_t key = 0u;
    if (!he_canonical_place_var_key_find(st, id, &key))
        return NULL;
    CettaMamPlace found;
    if (cetta_mam_place_lookup(&st->env, scope, key, &found) !=
        CETTA_MAM_PLACE_BOUND)
        return NULL;
    return st->roots[(uint32_t)found.syntax];
}

static inline CettaMamPlaceScope he_canonical_current_place_scope(void) {
    if (!g_he_canonical_driver || !g_he_canonical_driver->places ||
        g_he_canonical_driver->places->env.used == 0u)
        return 0u;
    HeCanonicalFrame *top =
        (HeCanonicalFrame *)g_he_canonical_driver->stack.top;
    return top ? top->place_scope : 0u;
}

static bool he_canonical_has_active_places(void) {
    return he_canonical_current_place_scope() != 0u;
}

static Atom *he_canonical_resolve_active_var(VarId id) {
    CettaMamPlaceScope scope = he_canonical_current_place_scope();
    return scope ? he_canonical_place_lookup(g_he_canonical_driver, scope, id)
                 : NULL;
}

static Atom *he_canonical_place_materialize_rec(const HeCanonicalDriver *driver,
                                                CettaMamPlaceScope scope,
                                                Arena *a, Atom *atom,
                                                bool nested,
                                                EvalNodeMemo *memo) {
    if (!atom || !atom_has_vars(atom))
        return atom;
    if (atom->kind == ATOM_VAR) {
        Atom *bound = he_canonical_place_lookup(driver, scope, atom->var_id);
        return bound ? bound : atom;
    }
    if (atom->kind != ATOM_EXPR || atom->expr.len == 0u)
        return atom;
    uintptr_t cached = 0u;
    if (eval_node_memo_find(memo, atom, nested ? 1u : 0u, &cached))
        return (Atom *)cached;
    CettaExprLen len = atom->expr.len;
    Atom *inline_elems[8];
    Atom **elems = len <= 8u
        ? inline_elems : arena_alloc(a, sizeof(*elems) * (size_t)len);
    bool changed = false;
    for (CettaExprIndex i = 0u; i < len; i++) {
        Atom *orig = atom->expr.elems[i];
        Atom *rep = he_canonical_place_materialize_rec(
            driver, scope, a, orig, true, memo);
        elems[i] = rep;
        if (rep != orig)
            changed = true;
    }
    Atom *res = atom;
    if (changed) {
        bool preserve = nested && atom_is_he_evaluated(atom) &&
            eval_current_language_id() == CETTA_LANGUAGE_HE &&
            active_eval_session()->profile == cetta_profile_he_compat();
        res = atom_expr(a, elems, len);
        if (res && preserve)
            res = atom_he_evaluated_copy(a, res);
    }
    eval_node_memo_store(memo, atom, nested ? 1u : 0u, (uintptr_t)res);
    return res;
}

static Atom *he_canonical_place_materialize(const HeCanonicalDriver *driver,
                                            CettaMamPlaceScope scope,
                                            Arena *a, Atom *atom) {
    if (!scope || !atom || !atom_has_vars(atom))
        return atom;
    if (atom->kind == ATOM_VAR) {
        Atom *bound = he_canonical_place_lookup(driver, scope, atom->var_id);
        return bound ? bound : atom;
    }
    EvalNodeMemo memo = {0};
    Atom *res = he_canonical_place_materialize_rec(
        driver, scope, a, atom, false, &memo);
    eval_node_memo_free(&memo);
    return res;
}

static Atom *he_canonical_materialize_active(Arena *a, Atom *atom) {
    CettaMamPlaceScope scope = he_canonical_current_place_scope();
    return scope ? he_canonical_place_materialize(
                       g_he_canonical_driver, scope, a, atom)
                 : atom;
}

/* Shallow O(arity) resolution of direct ATOM_VAR children only, leaving
 * compound children uncopied so deep chains like (+ $x0 (+ $x1 ...)) stay O(N). */
static Atom *he_canonical_place_resolve_direct_vars(
    const HeCanonicalDriver *driver, CettaMamPlaceScope scope,
    Arena *a, Atom *expr) {
    if (!scope || !expr || expr->kind != ATOM_EXPR || expr->expr.len == 0u ||
        !atom_has_vars(expr))
        return expr;
    CettaExprLen len = expr->expr.len;
    bool changed = false;
    for (CettaExprIndex i = 0u; i < len; i++) {
        Atom *el = expr->expr.elems[i];
        if (el && el->kind == ATOM_VAR &&
            he_canonical_place_lookup(driver, scope, el->var_id)) {
            changed = true;
            break;
        }
    }
    if (!changed)
        return expr;
    Atom *inline_elems[8];
    Atom **elems = len <= 8u
        ? inline_elems : arena_alloc(a, sizeof(*elems) * (size_t)len);
    for (CettaExprIndex i = 0u; i < len; i++) {
        Atom *el = expr->expr.elems[i];
        if (el && el->kind == ATOM_VAR) {
            Atom *bound = he_canonical_place_lookup(driver, scope, el->var_id);
            elems[i] = bound ? bound : el;
        } else {
            elems[i] = el;
        }
    }
    return atom_expr(a, elems, len);
}

static bool he_retained_execution_active(void) {
    return g_he_canonical_driver && g_he_canonical_driver->retained &&
        eval_current_language_id() == CETTA_LANGUAGE_HE;
}

#include "eval_he_value_index.inc"

static bool he_canonical_query_closed(bool source_closed) {
    HeCanonicalFrame *frame = g_he_canonical_driver
        ? (HeCanonicalFrame *)g_he_canonical_driver->stack.top : NULL;
    return frame && frame->kind == HE_CANONICAL_CALL
        ? frame->query_closed : source_closed;
}

static void metta_call_impl(Space *s, Arena *a, Atom *atom, Atom *etype,
    int fuel, bool preserve_bindings, const Bindings *initial_env,
#if CETTA_PRIME_EVAL_STACK
    int strict_ready_argument,
#endif
    OutcomeSet *os);

static bool he_canonical_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *setting = getenv("CETTA_HE_CANONICAL_EXECUTION");
        enabled = !setting || strcmp(setting, "1") == 0;
    }
    return (enabled || he_retained_execution_active()) &&
        eval_current_language_id() == CETTA_LANGUAGE_HE;
}

/* Even an all-unbound frame carries a lexical identity. Only an
 * environment without any such obligations can be omitted. */
static inline bool he_environment_vacant(const Bindings *b) {
    return !b || (!b->len && !b->eq_len && !b->frame_index && !b->owners &&
                  !b->prime_ext && !b->lookup_index);
}

static HeCanonicalFrame *he_canonical_push(HeCanonicalKind kind,
    Space *s, Arena *a, Atom *atom, Atom *type, int fuel,
    const Bindings *env, bool preserve, OutcomeSet *target) {
    HeCanonicalFrame *pusher =
        (HeCanonicalFrame *)g_he_canonical_driver->stack.top;
    HeCanonicalFrame *frame = g_he_canonical_driver->free_frames;
    if (frame) {
        g_he_canonical_driver->free_frames = *(void **)frame;
    } else {
        frame = malloc(sizeof(*frame));
        if (!frame) {
            eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_CAPACITY);
            return NULL;
        }
        outcome_set_init(&frame->child);
        outcome_set_init(&frame->work);
        outcome_set_init(&frame->paths);
    }
    memset(frame, 0, offsetof(HeCanonicalFrame, child));
    /* A frame joins its pusher's run when it delivers into that run's
     * buffer. Any other relay opens its own run, possibly on the same
     * buffer: an enclosing run classifies nothing while it is open. */
    if (pusher && pusher->delivery && pusher->delivery->set == target) {
        frame->delivery = pusher->delivery;
        frame->env_settled_above = pusher->env_settled_above ||
            (pusher->kind == HE_CANONICAL_DISPATCH && pusher->relay_redirected);
    }
    frame->kind = kind;
    frame->active = true;
    frame->target_owner = pusher && target == pusher->target ? pusher->target_owner : pusher;
    frame->space = s;
    frame->arena = a;
    frame->atom = atom;
    frame->type = type;
    frame->fuel = fuel;
    frame->target = target;
    frame->preserve_bindings = preserve;
    frame->place_scope = pusher ? pusher->place_scope : 0u;
    if (kind == HE_CANONICAL_EVALUATE) {
        frame->evaluation_depth.entered = true;
        g_metta_eval_depth++;
    }
    frame->query_closed = eval_gc_enabled() && atom && !atom_contains_vars(atom);
    /* A newly acquired frame has no old environment to replace. Fork
     * directly into its final owner, retaining branch-local writes. */
    if (he_environment_vacant(env)) {
        frame->env.cycle_state = BINDINGS_CYCLE_ACYCLIC;
    } else if (!bindings_clone(&frame->env, env)) {
        metta_eval_depth_guard_leave(&frame->evaluation_depth);
        *(void **)frame = g_he_canonical_driver->free_frames;
        g_he_canonical_driver->free_frames = frame;
        eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
        return NULL;
    }
    eval_gc_root_frame_enter(&frame->lexical_root,
        &frame->atom, &frame->env, &frame->type);
    /* All remaining atom-bearing fields are registered below or by the
     * argument/register owner. There is no suspended C-local state in this
     * lexical frame; collection occurs between continuation operations. */
    eval_gc_root_frame_suspend_precisely(&frame->lexical_root);
    /* A run's buffer is rooted once, by the relay that opened the run. */
    eval_gc_root_frame_enter_outcome_continuation(&frame->child_root,
        frame->live, 4u, &frame->child, frame->delivery ? NULL : target);
    eval_gc_root_frame_enter_outcome_continuation(&frame->work_root,
        NULL, 0u, &frame->work, &frame->paths);
    cetta_owned_frame_push(&g_he_canonical_driver->stack, &frame->link);
    cetta_runtime_stats_update_max(CETTA_RUNTIME_COUNTER_HE_CANONICAL_FRAME_PEAK,
        (uint64_t)g_he_canonical_driver->stack.depth);
    return frame;
}

static void he_delivery_truncate(HeDelivery *d, CettaCount start) {
    OutcomeSet *set = d->set;
    for (CettaCount i = start; i < set->len; i++)
        outcome_free_fields(&set->items[i]);
    if (set->len > start)
        set->len = start;
    if (d->classified > start)
        d->classified = start;
    while (d->odd_len && d->odd[d->odd_len - 1u] >= start)
        d->odd_len--;
}

/* A match frame's scan, its pins released. */
static void he_canonical_match_scan_close(HeCanonicalFrame *frame) {
    if (!frame->match_scan)
        return;
    if (frame->match_scan->join) space_match_join_free(frame->match_scan->join);
    else space_match_scan_release(&frame->match_scan->scan);
    free(frame->match_scan);
    frame->match_scan = NULL;
}

/* Release a frame that has left the stack: restore what it saved, drop a
 * relay's unpublished range, and return its memory to the driver. */
static inline void he_release_frontier(OutcomeSet *set) {
    if (set->items == set->inline_items) {
        outcome_set_clear(set);
        set->payload_owner = NULL;
    } else {
        outcome_set_free(set);
    }
}

static void he_canonical_release(HeCanonicalFrame *frame) {
    frame->active = false;
    if (frame->hoist_active) {
        frame->hoist_active = false;
        if (g_he_hoist_active_count > 0u)
            g_he_hoist_active_count--;
    }
    he_canonical_match_scan_close(frame);
    if (frame->saved_context) {
        *active_eval_options() = frame->saved_context->options;
        g_metta_eval_depth = frame->saved_context->depth;
        g_eval_observation_demand_present = frame->saved_context->demand_present;
        g_eval_observation_demand = frame->saved_context->demand;
        free(frame->saved_context);
        frame->saved_context = NULL;
    }
    if (frame->delivery_owner) frame->delivery_owner->delivery_pending = false;
    if (frame->kind == HE_CANONICAL_READER)
        cetta_fs_close_owned_silent(g_library_context, frame->live[0]);
    if (frame->provider) {
        cetta_owned_execution_cancel(frame->provider);
        free(frame->provider);
        frame->provider = NULL;
    }
    /* A relay that leaves without publishing drops its children's results,
     * as the unpublished buffer did. */
    if (frame->relay_redirected && !frame->relay_finished)
        he_delivery_truncate(frame->delivery, frame->range_start);
    if (frame->owns_delivery) {
        HeDelivery *d = frame->delivery;
        free(d->odd);
        free(d->special);
        free(d);
    }
    if (frame->saved_options) {
        *active_eval_options() = *frame->saved_options;
        free(frame->saved_options);
    }
    while (frame->instructions.top)
        he_instruction_pop(&frame->instructions);
    if (frame->argument_initialized)
        interpret_function_args_frame_cleanup(&frame->argument_state->argument);
    if (frame->tuple_initialized)
        interpret_tuple_frame_cleanup(&frame->argument_state->tuple);
    free(frame->argument_state);
    if (frame->owns_registers) {
        eval_gc_root_frame_leave(&frame->registers->root);
        free(frame->registers->source);
        free(frame->registers->types);
        free(frame->registers->prefix);
        free(frame->registers);
    }
    if (frame->types) {
        eval_gc_root_frame_leave(&frame->type_root);
        free(frame->types);
    }
    eval_observation_demand_leave(&frame->observation);
    metta_eval_depth_guard_leave(&frame->evaluation_depth);
    eval_gc_root_frame_leave(&frame->work_root);
    eval_gc_root_frame_leave(&frame->child_root);
    eval_gc_root_frame_leave(&frame->lexical_root);
    he_release_frontier(&frame->paths);
    he_release_frontier(&frame->work);
    he_release_frontier(&frame->child);
    bindings_free(&frame->env);
    free(frame->match_spaces);
    deferred_space_set_free(&frame->deferred_spaces);
    *(void **)frame = g_he_canonical_driver->free_frames;
    g_he_canonical_driver->free_frames = frame;
}

static void he_canonical_pop(void) {
    he_canonical_release((HeCanonicalFrame *)cetta_owned_frame_pop(
        &g_he_canonical_driver->stack));
}

/* Retire only input roots whose consumer has finished. CALL phase one is a
 * non-invocation relay: publication reads its answers, not its original call,
 * type or prefix. A typed dispatch frontend can do the same after its sole
 * delivery owns the complete invocation and its independent return target.
 * Invocation/control frames with remaining publication work retain theirs. */
static void he_canonical_retire_input_roots(HeCanonicalFrame *frame) {
    frame->atom = NULL;
    frame->type = NULL;
    memset(frame->live, 0, sizeof(frame->live));
    bindings_free(&frame->env);
    bindings_init(&frame->env);
}

static void he_canonical_publish_range(HeCanonicalFrame *frame,
    OutcomeSet *source, CettaCount first, CettaCount last, bool invocation);

/* A lifting frame (metta) publishes its computation's answers; the
 * computation's no-answer marker is not one of them. */
static __attribute__((cold, noinline)) void he_canonical_publish_lifted(
    HeCanonicalFrame *frame, OutcomeSet *source, CettaCount first,
    CettaCount last, bool invocation) {
    frame->lift_answers = false;
    for (CettaCount i = first; i < last; i++) {
        Atom *lifted = outcome_atom_materialize(frame->arena,
                                                &source->items[i]);
        if (lifted && !atom_is_legacy_empty_sentinel(lifted))
            he_canonical_publish_range(frame, source, i, i + 1u, invocation);
    }
    frame->lift_answers = true;
}

/* What a call's caller reads bindings through: the call and the types it was
 * asked at (a delivery's owner's too). */
static size_t he_canonical_call_roots(const HeCanonicalFrame *frame,
    Atom **roots) {
    size_t count = 0u;
    roots[count++] = frame->atom;
    if (frame->type)
        roots[count++] = frame->type;
    if (frame->live[2])
        roots[count++] = frame->live[2];
    return count;
}

static void he_canonical_publish_range(HeCanonicalFrame *frame,
    OutcomeSet *source, CettaCount first, CettaCount last, bool invocation) {
    if (__builtin_expect(frame->lift_answers, 0)) {
        he_canonical_publish_lifted(frame, source, first, last, invocation);
        return;
    }
    /* A closed publication reads no bindings through the call or its types
     * (he_last_call): what it keeps is what the answer and its goals reach. */
    bool closed = invocation && frame->publish_closed &&
        frame->preserve_bindings;
    for (CettaCount i = first; i < last; i++) {
        Outcome *out = &source->items[i];
        Atom *value = outcome_preview_atom(out);
        if (invocation && he_not_reducible(value)) {
            /* The call stands for the answer; a closed publication keeps
             * only the bindings that call reaches. */
            Bindings reached;
            bool use_reached = closed && bindings_has_any_entries(&out->env) &&
                bindings_project_reachable(&out->env, &frame->atom, 1u,
                                           &reached);
            outcome_set_add_prefixed(frame->arena, frame->target,
                frame->atom, use_reached ? &reached : &out->env, &frame->env,
                frame->preserve_bindings);
            if (use_reached)
                bindings_free(&reached);
            continue;
        }
        /* The callee's bindings reach the caller only through the call, its
         * expected type (a delivery's owner's too) and the answer: keep what
         * those, and the answer's delayed goals, reach, then merge with the
         * caller's environment. */
        Outcome projected;
        bool use_projected = false;
        if (invocation && frame->preserve_bindings &&
            out->kind == CETTA_OUTCOME_INLINE &&
            !variant_instance_present(&out->variant) &&
            bindings_has_any_entries(&out->env)) {
            Atom *roots[5];
            size_t root_count = closed
                ? 0u : he_canonical_call_roots(frame, roots);
            roots[root_count++] = value;
            if (out->delayed)
                roots[root_count++] = out->delayed;
            Bindings env;
            if (bindings_project_reachable(&out->env, roots, root_count,
                                           &env)) {
                projected = *out;
                projected.env = env;
                use_projected = true;
            }
        }
        outcome_set_add_prefixed_outcome(frame->arena, frame->target,
            use_projected ? &projected : out,
            invocation ? &frame->env : NULL, frame->preserve_bindings);
        if (use_projected)
            bindings_free(&projected.env);
    }
}

static void he_canonical_evaluate_publish_range(HeCanonicalFrame *frame,
        CettaCount first, CettaCount last) {
    Bindings empty;
    bindings_init(&empty);
    for (CettaCount i = first; i < last; ++i) {
        Atom *answer = outcome_atom_materialize_traced(frame->arena,
            &frame->child.items[i], CETTA_RUNTIME_COUNTER_OUTCOME_VARIANT_MATERIALIZE_TOP_LEVEL);
        if (answer && answer->kind == ATOM_EXPR && !atom_is_he_evaluated(answer) &&
            !atom_is_legacy_empty_or_error(answer) && atom_eq(answer, frame->atom))
            answer = atom_he_evaluated_copy(frame->arena, answer);
        CettaCount before = frame->target->len;
        outcome_set_add(frame->target, answer,
            frame->preserve_bindings ? &frame->child.items[i].env : &empty);
        if (frame->target->len > before)
            outcome_set_delay_last(frame->target, frame->child.items[i].delayed);
    }
}

/* Successes are stable under HE's visible-frontier normalization. Error and
 * Empty candidates wait until the producer closes; neither can be retracted
 * after a host has observed it. Input frontiers are not consumed here. */
static void he_canonical_frontier_publish(HeCanonicalFrame *frame, OutcomeSet *source,
        bool invocation, bool normalize, bool complete) {
    HeCanonicalFrontier *frontier = source == &frame->child ? &frame->child_frontier
        : source == &frame->paths ? &frame->paths_frontier : NULL;
    assert(frontier && frontier->seen <= source->len);
    assert(source != frame->target);
    if (frontier->finished) return;
    if (invocation && frame->answers_as_expression && source == &frame->paths &&
        frontier->seen < source->len)
        he_require_expression_answers(frame->space, frame->arena, NULL, source, frontier->seen);
    for (CettaCount i = frontier->seen; i < source->len; ++i) {
        bool empty = normalize && outcome_atom_is_empty_result(frame->arena, &source->items[i]);
        bool error = normalize && outcome_atom_is_error(frame->arena, &source->items[i]);
        frontier->nonempty |= !empty;
        frontier->success |= !empty && !error;
        if (normalize && (empty || error)) continue;
        if (frame->kind == HE_CANONICAL_EVALUATE)
            he_canonical_evaluate_publish_range(frame, i, i + 1u);
        else he_canonical_publish_range(frame, source, i, i + 1u, invocation);
    }
    frontier->seen = source->len;
    if (complete && normalize && !frontier->success) {
        for (CettaCount i = 0; i < source->len; ++i) {
            if (frontier->nonempty && outcome_atom_is_empty_result(frame->arena, &source->items[i])) continue;
            if (frame->kind == HE_CANONICAL_EVALUATE)
                he_canonical_evaluate_publish_range(frame, i, i + 1u);
            else he_canonical_publish_range(frame, source, i, i + 1u, invocation);
        }
    }
    /* Only unresolved fallback candidates can still affect publication.
     * The receiver owns the forwarded payloads; keep this buffer's capacity
     * for later returns without retaining consumed contexts and roots. */
    if (!normalize || frontier->success || complete) {
        outcome_set_clear(source);
        frontier->seen = 0u;
    }
    if (complete) frontier->finished = true;
}

static void he_canonical_publish(HeCanonicalFrame *frame, OutcomeSet *source, bool invocation) {
    if (he_retained_execution_active() && (source == &frame->child || source == &frame->paths))
        he_canonical_frontier_publish(frame, source, invocation, false, true);
    else he_canonical_publish_range(frame, source, 0u, source->len, invocation);
}

/* A delivery publishes its owner's answers into the owner's target, so the
 * owner's requested type (live[2]) is observed beside the delivery's own,
 * refined, type. */
static bool he_frame_call_closed(const HeCanonicalFrame *frame) {
    return frame->atom && !atom_has_vars(frame->atom) &&
        !bindings_value_has_captured_support(frame->atom) &&
        (!frame->type || !atom_has_vars(frame->type)) &&
        !bindings_value_has_captured_support(frame->type) &&
        (!frame->live[2] || !atom_has_vars(frame->live[2])) &&
        !bindings_value_has_captured_support(frame->live[2]);
}

static bool he_relay_may_redirect(const HeCanonicalFrame *frame) {
    /* A retained observer cannot publish provisional entries from a shared
     * relay buffer. Each caller completes its own frontier first. */
    if (he_retained_execution_active()) return false;
    if (!frame->preserve_bindings)
        return false;
    switch (frame->kind) {
    case HE_CANONICAL_CALL:
    case HE_CANONICAL_BIND:
    case HE_CANONICAL_CALLER:
    case HE_CANONICAL_RESULT:
    case HE_CANONICAL_MATCH:
        return true;
    case HE_CANONICAL_DISPATCH:
        /* A closed call can still owe a result check. Direct delivery to a
         * let would expose a provisional answer before that check runs. */
        return !frame->answers_as_expression && he_frame_call_closed(frame);
    default:
        return false;
    }
}

/* Where a relay's children deliver: its own buffer, or the run's buffer. */
static OutcomeSet *he_relay_sink(HeCanonicalFrame *frame, OutcomeSet *own) {
    if (frame->relay_redirected)
        return frame->delivery->set;
    if (own->len || !frame->target || !he_relay_may_redirect(frame))
        return own;
    if (!frame->delivery) {
        HeDelivery *d = cetta_malloc(sizeof(*d));
        if (!d) {
            eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
            return own;
        }
        memset(d, 0, sizeof(*d));
        d->set = frame->target;
        d->classified = frame->target->len;
        frame->delivery = d;
        frame->owns_delivery = true;
    }
    frame->relay_redirected = true;
    frame->range_start = frame->target->len;
    return frame->target;
}

/* Projection onto ground roots keeps an environment's constraints, owners
 * and Prime state, and nothing else. */
static bool he_bindings_vanish_under_projection(const Bindings *env) {
    return !env->eq_len && !env->owners && !bindings_prime_present(env);
}

/* 0: plain, a ground value whose publication through a closed call is
 * (value, caller environment); 1: needs the invocation transform; 2: may be
 * Empty or an error, which normalization reads. */
static unsigned he_delivery_item_class(const Outcome *out) {
    if (out->kind != CETTA_OUTCOME_INLINE || !out->atom ||
        variant_instance_present(&out->variant))
        return 2u;
    Atom *value = out->atom;
    if (value->kind == ATOM_VAR || atom_is_legacy_empty_sentinel(value) ||
        atom_is_error(value))
        return 2u;
    if (out->delayed || atom_has_vars(value) || he_not_reducible(value) ||
        !he_bindings_vanish_under_projection(&out->env))
        return 1u;
    return 0u;
}

/* Classify the items that arrived since the last finish. A plain item in a
 * range whose closed call above will publish it with that call's
 * environment carries no environment of its own from here on. */
static bool he_delivery_classify(HeDelivery *d, CettaCount start,
    bool settled) {
    OutcomeSet *set = d->set;
    for (CettaCount i = d->classified; i < set->len; i++) {
        Outcome *item = &set->items[i];
        unsigned cls = he_delivery_item_class(item);
        if (!cls) {
            if (settled && i >= start && bindings_has_any_entries(&item->env)) {
                bindings_free(&item->env);
                bindings_init(&item->env);
            }
            continue;
        }
        if (d->odd_len == d->odd_cap) {
            size_t cap = d->odd_cap ? d->odd_cap * 2u : 16u;
            if (cap <= d->odd_cap || cap > SIZE_MAX / sizeof(*d->odd))
                return false;
            CettaCount *odd = cetta_realloc(d->odd, cap * sizeof(*odd));
            if (!odd) return false;
            d->odd = odd;
            bool *special = cetta_realloc(d->special, cap * sizeof(*special));
            if (!special) return false;
            d->special = special;
            d->odd_cap = cap;
        }
        d->odd[d->odd_len] = i;
        d->special[d->odd_len++] = cls == 2u;
    }
    d->classified = set->len;
    return true;
}

/* Publish a relay's results: the old publication on its own buffer, or on
 * its range of the run's buffer only where the range's items need it. */
static void he_relay_finish(HeCanonicalFrame *frame, OutcomeSet *own,
    bool invocation, bool normalize) {
    if (!frame->relay_redirected) {
        if (he_retained_execution_active()) {
            he_canonical_frontier_publish(frame, own, invocation, normalize, true);
            return;
        }
        if (normalize)
            outcome_set_normalize_visible_frontier(frame->arena, own);
        he_canonical_publish(frame, own, invocation);
        return;
    }
    frame->relay_finished = true;
    if (!invocation && !normalize)
        return;
    HeDelivery *d = frame->delivery;
    CettaCount start = frame->range_start;
    if (d->set->len == start)
        return;
    /* A plain answer's environment vanishes under a closed call's
     * publication; an open call or type keeps what it reaches. */
    if (!he_delivery_classify(d, start,
            (invocation && he_frame_call_closed(frame)) || frame->env_settled_above)) {
        he_delivery_truncate(d, start);
        eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
        return;
    }
    size_t low = 0u, high = d->odd_len;
    while (low < high) {
        size_t middle = low + (high - low) / 2u;
        if (d->odd[middle] < start)
            low = middle + 1u;
        else
            high = middle;
    }
    bool rework;
    if (invocation) {
        /* A closed call above publishes a plain answer with its own
         * environment; this call's environment vanishes under it. */
        rework = low < d->odd_len || !frame->env_settled_above ||
            !he_bindings_vanish_under_projection(&frame->env);
    } else {
        rework = false;
        for (size_t i = low; !rework && i < d->odd_len; i++)
            rework = d->special[i];
    }
    if (!rework)
        return;
    OutcomeSet range;
    outcome_set_init(&range);
    OutcomeSet *set = d->set;
    for (CettaCount i = start; i < set->len; i++)
        outcome_set_add_existing_move(&range, &set->items[i]);
    he_delivery_truncate(d, start);
    if (normalize)
        outcome_set_normalize_visible_frontier(frame->arena, &range);
    he_canonical_publish(frame, &range, invocation);
    outcome_set_free(&range);
}

static bool he_canonical_argument_schedule(Space *s, Arena *a, Atom *type,
    Atom *atom, int fuel, const Bindings *env, OutcomeSet *os) {
    if (!g_he_canonical_driver)
        return false;
    HeCanonicalFrame *frame = he_canonical_push(HE_CANONICAL_BIND,
        s, a, atom, type, fuel, env, true, os);
    if (frame)
        frame->typed = true;
    return true;
}

/* Whether a frame pushed now may answer into os: the running instruction
 * waits for it there. Stack-local foreign result sets cannot become
 * suspended targets. */
static bool he_canonical_instruction_target(const OutcomeSet *os) {
    HeCanonicalFrame *frame = g_he_canonical_driver
        ? (HeCanonicalFrame *)g_he_canonical_driver->stack.top : NULL;
    if (!frame || frame->kind != HE_CANONICAL_INSTRUCTION ||
        !frame->instructions.top)
        return false;
    HeInstructionFrame *instruction =
        (HeInstructionFrame *)frame->instructions.top;
    return os == &instruction->inner || os == instruction->target;
}

static HeCanonicalFrame *he_canonical_caller_push(Space *s, Arena *a,
    Atom *type, Atom *atom, int fuel, const Bindings *prefix, bool preserve,
    OutcomeSet *os, bool *scheduled) {
    *scheduled = he_canonical_instruction_target(os);
    if (!*scheduled)
        return NULL;
    return he_canonical_push(HE_CANONICAL_CALLER, s, a, atom, type, fuel,
        prefix, preserve, os);
}

static bool he_canonical_caller_schedule(Space *s, Arena *a, Atom *type,
    Atom *atom, int fuel, const Bindings *prefix, bool preserve,
    OutcomeSet *os) {
    bool scheduled;
    he_canonical_caller_push(s, a, type, atom, fuel, prefix, preserve, os,
        &scheduled);
    return scheduled;
}

/* What a native call answered, into its caller's target. */
static void he_canonical_answer_native(Space *s, Arena *a,
    CettaCallOutcome answered, const Bindings *env, OutcomeSet *os) {
    Atom *expression = NULL;
    if (!sequence_native_call(s, a, answered, false, atom_symbol(a, "Atom"),
                              env, os, &expression) && expression)
        outcome_set_add(os, expression, env);
}

/* fs:with-open-read opens its reader and leaves the body to a frame that
 * holds the reader (live[0]) and closes it as it leaves, however it leaves:
 * a body that reads a long file runs on the owned stack like any other. */
static bool he_canonical_reader_schedule(Space *s, Arena *a, Atom *call,
    int fuel, const Bindings *env, OutcomeSet *os) {
    if (!he_canonical_instruction_target(os) || g_hyperpose_thread_unsafe_requested ||
        !g_library_context || !(g_library_context->active_mask & CETTA_LIBRARY_FS))
        return false;
    CettaCallOutcome answered;
    Atom *reader = fs_reader_open(g_library_context, a, call->expr.elems + 1u,
        (uint32_t)expr_nargs(call), &answered);
    if (!reader) {
        he_canonical_answer_native(s, a, answered, env, os);
        return true;
    }
    HeCanonicalFrame *frame = he_canonical_push(HE_CANONICAL_READER, s, a,
        call, NULL, fuel, env, true, os);
    if (frame)
        frame->live[0] = reader;
    else
        cetta_fs_close_owned_silent(g_library_context, reader);
    return true;
}

static void he_canonical_resume_reader(HeCanonicalFrame *frame) {
    Arena *a = frame->arena;
    if (!frame->phase) {
        frame->phase = 1u;
        Bindings empty;
        bindings_init(&empty);
        he_canonical_push(HE_CANONICAL_CALLER, frame->space, a,
            atom_expr2(a, expr_arg(frame->atom, 1u), frame->live[0]), NULL,
            eval_get_default_fuel(), &empty, false, &frame->child);
        return;
    }
    he_canonical_answer_native(frame->space, a,
        fs_reader_answers(a, &frame->child), &frame->env, frame->target);
    he_canonical_pop();
}

/* The same for metta, whose caller lifts the nested computation's answers:
 * the frame drops the computation's no-answer marker as it publishes. */
static bool he_canonical_lifting_caller_schedule(Space *s, Arena *a,
    Atom *type, Atom *atom, int fuel, const Bindings *prefix, bool preserve,
    OutcomeSet *os) {
    bool scheduled;
    HeCanonicalFrame *caller = he_canonical_caller_push(s, a, type, atom,
        fuel, prefix, preserve, os, &scheduled);
    if (caller)
        caller->lift_answers = true;
    return scheduled;
}

static void he_canonical_instruction_push(HeCanonicalFrame *parent, Atom *invocation,
    Atom *atom, Atom *type, const Bindings *env, bool public_instruction,
    bool allow_tail, OutcomeSet *target) {
    HeCanonicalFrame *frame = he_canonical_push(HE_CANONICAL_INSTRUCTION,
        parent->space, parent->arena, atom, type, parent->fuel,
        env, parent->preserve_bindings, target);
    if (frame) {
        frame->typed = public_instruction;
        frame->selected = allow_tail;
        frame->query_closed |= parent->query_closed;
        frame->control = he_instruction_control_plan(atom);
        frame->live[0] = atom;
        if (!public_instruction && invocation && !he_minimal_instruction(invocation) &&
            atom_head_symbol_id(atom) == g_builtin_syms.function)
            frame->live[0] = invocation;
    }
}

/* Whether a frame's answers tell its caller what they bind. */
static bool he_canonical_tells_bindings(const HeCanonicalFrame *frame) {
    return frame->preserve_bindings && !frame->query_closed;
}

/* The operand of a control has been started on the frame above it.  When
 * neither the pattern and the bodies, which wait for it, nor the control's
 * caller can read a variable of the operand, it is evaluated as a query
 * without variables is: it has nothing to tell but its answers.  A frame
 * whose environment still binds something is left as it is: what its
 * variables stand for is not seen in the atoms compared here. */
static void he_canonical_operand_started(
    const HeCanonicalFrame *frame, HeCanonicalFrame *operand) {
    if (!operand || operand->query_closed || !eval_gc_enabled() ||
        frame->place_scope != 0u ||
        he_canonical_tells_bindings(frame) ||
        !bindings_logically_empty(&frame->env) ||
        cetta_observation_atoms_share_variable(operand->atom, frame->type))
        return;
    if (atom_head_symbol_id(frame->atom) == g_builtin_syms.let_star) {
        Atom *blist = expr_arg(frame->atom, 0u);
        Atom *body = expr_arg(frame->atom, 1u);
        if (!blist || blist->kind != ATOM_EXPR ||
            frame->let_star_index >= blist->expr.len ||
            blist->expr.len - frame->let_star_index > 16u ||
            cetta_observation_atoms_share_variable(operand->atom, body))
            return;
        Atom *cur = blist->expr.elems[frame->let_star_index];
        if (cur && cur->kind == ATOM_EXPR && cur->expr.len == 2u &&
            cetta_observation_atoms_share_variable(operand->atom, cur->expr.elems[0]))
            return;
        for (CettaExprIndex j = frame->let_star_index + 1u; j < blist->expr.len; j++) {
            if (cetta_observation_atoms_share_variable(operand->atom, blist->expr.elems[j]))
                return;
        }
        operand->query_closed = true;
        return;
    }
    for (CettaExprIndex i = 0u; i < expr_nargs(frame->atom); i++) {
        if (i != frame->control.source &&
            cetta_observation_atoms_share_variable(operand->atom, expr_arg(frame->atom, i)))
            return;
    }
    operand->query_closed = true;
}

/* The same for the argument INDEX of a call or a tuple, for which the other
 * arguments and the call wait.  A long tuple is not looked through. */
#define HE_CANONICAL_ARGUMENTS_LOOKED_AT 16u
static void he_canonical_argument_started(
    const HeCanonicalFrame *frame, CettaExprIndex index, const Bindings *env) {
    HeCanonicalFrame *argument =
        (HeCanonicalFrame *)g_he_canonical_driver->stack.top;
    const HeCanonicalRegisters *registers = frame->registers;
    if (!argument || argument == frame || argument->kind != HE_CANONICAL_BIND ||
        argument->query_closed || !eval_gc_enabled() ||
        he_canonical_tells_bindings(frame) ||
        registers->len > HE_CANONICAL_ARGUMENTS_LOOKED_AT ||
        !bindings_logically_empty(env) ||
        cetta_observation_atoms_share_variable(argument->atom, registers->op))
        return;
    for (CettaExprIndex i = 0u; i < registers->len; i++) {
        if ((i != index && cetta_observation_atoms_share_variable(argument->atom,
                i < index ? registers->prefix[i] : registers->source[i])) ||
            (registers->types && cetta_observation_atoms_share_variable(
                argument->atom, registers->types[i])))
            return;
    }
    argument->query_closed = true;
}

static void he_canonical_arguments_push(HeCanonicalFrame *parent,
    Atom *op, Atom **source, Atom **types, CettaExprLen len,
    const Bindings *env, OutcomeSet *target, bool typed) {
    HeCanonicalFrame *frame = he_canonical_push(
        typed ? HE_CANONICAL_ARGUMENTS : HE_CANONICAL_TUPLE,
        parent->space, parent->arena, NULL, NULL, parent->fuel,
        env, true, target);
    if (!frame)
        return;
    frame->query_closed = !he_canonical_tells_bindings(parent) &&
        !cetta_observation_atoms_share_variable(parent->atom, parent->type);
    HeCanonicalRegisters *registers = cetta_malloc(sizeof(*registers));
    if (!registers) { eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY); return; }
    memset(registers, 0, sizeof(*registers));
    registers->op = op;
    registers->len = len;
    if (len) {
        registers->source = cetta_malloc(sizeof(Atom *) * (size_t)len);
        registers->prefix = cetta_malloc(sizeof(Atom *) * (size_t)len);
        if (!registers->source || !registers->prefix) goto allocation_failed;
        memset(registers->prefix, 0, sizeof(Atom *) * (size_t)len);
        memcpy(registers->source, source, sizeof(Atom *) * (size_t)len);
        if (typed) {
            registers->types = cetta_malloc(sizeof(Atom *) * (size_t)len);
            if (!registers->types) goto allocation_failed;
            memcpy(registers->types, types, sizeof(Atom *) * (size_t)len);
        }
    }
    frame->registers = registers;
    frame->owns_registers = true;
    if (typed) {
        eval_gc_root_frame_enter_function_args_machine(&registers->root,
            &registers->op, registers->source, (size_t)len,
            registers->types, (size_t)len, registers->prefix,
            (size_t)len, target);
        frame->argument_state = cetta_malloc(sizeof(*frame->argument_state));
        if (!frame->argument_state) { eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY); return; }
        interpret_function_args_frame_init(&frame->argument_state->argument, 0u,
            &frame->env);
        frame->argument_initialized = true;
    } else {
        eval_gc_root_frame_enter_tuple_machine(&registers->root,
            NULL, 0u, registers->source, (size_t)len,
            registers->prefix, (size_t)len, &frame->env, target, NULL);
        frame->argument_state = cetta_malloc(sizeof(*frame->argument_state));
        if (!frame->argument_state) { eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY); return; }
        interpret_tuple_frame_init(&frame->argument_state->tuple, 0u,
            &frame->env, NULL);
        frame->tuple_initialized = true;
    }
    return;
allocation_failed:
    free(registers->source); free(registers->types); free(registers->prefix); free(registers);
    eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
}

static void he_canonical_argument_next(HeCanonicalFrame *frame,
    CettaExprIndex index, const Bindings *env,
    const VariantInstance *variant) {
    HeCanonicalFrame *child = he_canonical_push(frame->kind,
        frame->space, frame->arena, NULL, NULL, frame->fuel,
        env, true, frame->target);
    if (!child)
        return;
    child->query_closed = frame->query_closed;
    child->registers = frame->registers;
    if (frame->kind == HE_CANONICAL_ARGUMENTS) {
        child->argument_state = cetta_malloc(sizeof(*child->argument_state));
        if (!child->argument_state) { eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY); return; }
        interpret_function_args_frame_init(&child->argument_state->argument,
            index, &child->env);
        child->argument_initialized = true;
    } else {
        child->argument_state = cetta_malloc(sizeof(*child->argument_state));
        if (!child->argument_state) { eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY); return; }
        interpret_tuple_frame_init(&child->argument_state->tuple, (uint32_t)index,
            &child->env, variant);
        child->tuple_initialized = true;
    }
}

static void he_canonical_resume_arguments(HeCanonicalFrame *frame) {
    InterpretFunctionArgsFrame *argument = &frame->argument_state->argument;
    if (argument->state == INTERPRET_FUNCTION_ARGS_FRAME_AFTER_ITER_CHILD) {
        interpret_function_args_frame_finish_child(argument);
        argument->state = INTERPRET_FUNCTION_ARGS_FRAME_ITERATE;
    } else if (argument->state == INTERPRET_FUNCTION_ARGS_FRAME_AFTER_ONLY_CHILD) {
        he_canonical_pop();
        return;
    }
    const Bindings *child_env = NULL;
    InterpretFunctionArgsAction action = interpret_function_args_frame_step(
        frame->space, frame->arena, &frame->registers->op,
        frame->registers->source, frame->registers->types,
        frame->registers->len, frame->registers->prefix, frame->fuel,
        frame->target, argument, &child_env, NULL, true);
    if (action == INTERPRET_FUNCTION_ARGS_POP)
        he_canonical_pop();
    else if (action == INTERPRET_FUNCTION_ARGS_PUSH)
        he_canonical_argument_next(frame, argument->idx + 1u, child_env, NULL);
    else if (action == INTERPRET_FUNCTION_ARGS_WAIT)
        he_canonical_argument_started(frame, argument->idx, argument->env);
}

static void he_canonical_resume_tuple(HeCanonicalFrame *frame) {
    InterpretTupleFrame *tuple = &frame->argument_state->tuple;
    HeCanonicalRegisters *registers = frame->registers;
    Arena *a = frame->arena;
    if (tuple->state == INTERPRET_TUPLE_FRAME_AFTER_CHILD) {
        interpret_tuple_frame_finish_child(tuple);
    }
    if (tuple->idx == registers->len) {
        Atom *value = atom_expr(a, registers->prefix, registers->len);
        if (tuple->prefix_variant && variant_instance_present(tuple->prefix_variant))
            outcome_set_add_with_variant(frame->target, value,
                tuple->ctx, tuple->prefix_variant);
        else
            outcome_set_add(frame->target, value, tuple->ctx);
        he_canonical_pop();
        return;
    }
    if (tuple->state == INTERPRET_TUPLE_FRAME_ENTER) {
        if (!tuple->sub_initialized) {
            outcome_set_init(&tuple->sub);
            tuple->sub_initialized = true;
        } else {
            outcome_set_clear(&tuple->sub);
        }
        tuple->sub_index = 0u;
        frame->phase = 1u;
        tuple->state = INTERPRET_TUPLE_FRAME_ITERATE;
        Atom *elem = bindings_apply_if_vars(tuple->ctx, a,
            registers->source[tuple->idx]);
        he_canonical_argument_schedule(frame->space, a, NULL, elem,
            frame->fuel, tuple->ctx, &tuple->sub);
        he_canonical_argument_started(frame, tuple->idx, tuple->ctx);
        return;
    }
    /* Single deterministic outcome with trivially empty item bindings: advance
     * this frame in-place instead of constructing a BindingsBuilder or pushing
     * another HE_CANONICAL_TUPLE frame. */
    if (frame->phase == 1u && tuple->sub.len == 1u && !tuple->prefix_variant) {
        Outcome *item = &tuple->sub.items[0];
        Atom *value = item->atom;
        if (!atom_is_legacy_empty_sentinel(value) &&
            !outcome_atom_is_error(a, item) &&
            !variant_instance_present(&item->variant) &&
            item->env.len == 0u && item->env.eq_len == 0u &&
            !item->env.frame_index && !item->env.prime_ext &&
            !item->env.owners) {
            registers->prefix[tuple->idx] = value;
            if (frame->owns_registers)
                registers->source[tuple->idx] = NULL;
            outcome_set_clear(&tuple->sub);
            tuple->sub_index = 0u;
            tuple->idx++;
            if (tuple->idx == registers->len) {
                outcome_set_add(frame->target,
                    atom_expr(a, registers->prefix, registers->len),
                    tuple->ctx);
                he_canonical_pop();
                return;
            }
            frame->phase = 1u;
            tuple->state = INTERPRET_TUPLE_FRAME_ITERATE;
            Atom *elem = bindings_apply_if_vars(tuple->ctx, a,
                registers->source[tuple->idx]);
            he_canonical_argument_schedule(frame->space, a, NULL, elem,
                frame->fuel, tuple->ctx, &tuple->sub);
            he_canonical_argument_started(frame, tuple->idx, tuple->ctx);
            return;
        }
    }
    if (frame->phase == 1u) {
        frame->phase = 2u;
        if (!tuple->sub.len || !bindings_builder_init(
                &tuple->merged_builder, tuple->ctx)) {
            he_canonical_pop();
            return;
        }
        tuple->builder_initialized = true;
    }
    while (tuple->sub_index < tuple->sub.len) {
        Outcome *item = &tuple->sub.items[tuple->sub_index++];
        Atom *value = item->atom;
        if (atom_is_legacy_empty_sentinel(value) || outcome_atom_is_error(a, item)) {
            Bindings empty;
            bindings_init(&empty);
            outcome_set_add(frame->target, outcome_atom_materialize(a, item), &empty);
            continue;
        }
        const VariantInstance *variant = tuple->prefix_variant;
        if (variant_instance_present(&item->variant)) {
            if (variant && variant_instance_present(variant) &&
                !variant_instance_clone(&tuple->active_variant, variant))
                continue;
            if (!variant_instance_append_rebased(a, &tuple->active_variant,
                    &value, item->atom, &item->variant)) {
                variant_instance_free(&tuple->active_variant);
                continue;
            }
            tuple->active_variant_owned = true;
            variant = &tuple->active_variant;
        }
        BindingsMergeAttempt attempt;
        if (!bindings_builder_merge_or_clone(&tuple->merged_builder,
                tuple->ctx, &item->env, &attempt)) {
            if (tuple->active_variant_owned) {
                variant_instance_free(&tuple->active_variant);
                tuple->active_variant_owned = false;
            }
            continue;
        }
        /* Last outcome with no variant: reuse this tuple frame in-place so
         * long deterministic expressions stay O(1) in frame and GC-root depth. */
        if (tuple->sub_index == tuple->sub.len && !variant &&
            !tuple->prefix_variant) {
            Bindings next_env;
            bool replaced = false;
            if (!attempt.used_builder) {
                next_env = attempt.owned;
                bindings_init(&attempt.owned);
                replaced = true;
            } else {
                bindings_init(&next_env);
                if (bindings_clone(&next_env, attempt.env)) {
                    bindings_merge_attempt_finish(&tuple->merged_builder,
                                                  &attempt);
                    replaced = true;
                }
            }
            if (replaced) {
                bindings_builder_free(&tuple->merged_builder);
                tuple->builder_initialized = false;
                bindings_free(&frame->env);
                frame->env = next_env;
                registers->prefix[tuple->idx] = value;
                if (frame->owns_registers)
                    registers->source[tuple->idx] = NULL;
                outcome_set_clear(&tuple->sub);
                tuple->sub_index = 0u;
                tuple->idx++;
                tuple->state = INTERPRET_TUPLE_FRAME_ENTER;
                frame->phase = 0u;
                return;
            }
        }
        tuple->active_attempt = attempt;
        if (!tuple->active_attempt.used_builder)
            tuple->active_attempt.env = &tuple->active_attempt.owned;
        tuple->active_attempt_initialized = true;
        registers->prefix[tuple->idx] = value;
        tuple->state = INTERPRET_TUPLE_FRAME_AFTER_CHILD;
        he_canonical_argument_next(frame, tuple->idx + 1u,
            tuple->active_attempt.env, variant);
        return;
    }
    he_canonical_pop();
}

/* Mark a metta-level frame's answers: its own buffer, or the range its
 * children delivered into the run's buffer. */
static void he_frame_mark_answers(HeCanonicalFrame *frame, OutcomeSet *own) {
    if (frame->relay_redirected && frame->delivery)
        he_mark_answers_of(frame->arena, frame->atom, frame->delivery->set,
            frame->range_start);
    else
        he_mark_answers_of(frame->arena, frame->atom, own, 0u);
}

static void he_answer_evaluated(HeCanonicalFrame *frame, Atom *value,
    Atom *type, bool check, const Bindings *env, OutcomeSet *sink) {
    he_answer_evaluated_into(frame->space, frame->arena, value, type, check,
        frame->preserve_bindings, env, sink);
}

static void he_canonical_result_push(HeCanonicalFrame *parent,
    Atom *type, Outcome *seed, OutcomeSet *target) {
    HeCanonicalFrame *frame = he_canonical_push(HE_CANONICAL_RESULT,
        parent->space, parent->arena, parent->atom, type, parent->fuel,
        NULL, parent->preserve_bindings, target);
    if (frame) {
        frame->answers_as_expression = parent->answers_as_expression;
        outcome_set_add_existing(&frame->work, seed);
    }
}

static void he_canonical_tail_push(HeCanonicalFrame *frame,
    Atom *invocation, Atom *body, Atom *type, const Bindings *env, OutcomeSet *target);

static void he_canonical_resume_result(HeCanonicalFrame *frame) {
    Arena *a = frame->arena;
    if (frame->phase) {
        he_relay_finish(frame, &frame->child, false, false);
        he_canonical_pop();
        return;
    }
    Outcome *seed = &frame->work.items[0];
    Atom *preview = outcome_preview_atom(seed);
    if (he_not_reducible(preview) || atom_is_legacy_empty_sentinel(preview) ||
        outcome_atom_is_error(a, seed)) {
        he_canonical_publish(frame, &frame->work, false);
        he_canonical_pop();
        return;
    }
    if (atom_head_symbol_id(preview) == g_builtin_syms.function) {
        frame->phase = 1u;
        he_canonical_instruction_push(frame, frame->atom, outcome_atom_materialize(a, seed),
            frame->type, &seed->env, false, false,
            he_relay_sink(frame, &frame->child));
        return;
    }
    Atom *candidate = outcome_atom_materialize(a, seed);
    if (atom_is_he_evaluated(candidate)) {
        Atom *mat = (frame->place_scope != 0u && atom_has_vars(candidate))
            ? he_canonical_place_materialize(
                  g_he_canonical_driver, frame->place_scope, a, candidate)
            : candidate;
        if (mat == candidate) {
            he_answer_evaluated(frame, candidate, frame->type, true, &seed->env,
                &frame->child);
            he_canonical_publish(frame, &frame->child, false);
            he_canonical_pop();
            return;
        }
        candidate = mat;
    }
    if (preview->kind != ATOM_EXPR || !preview->expr.len ||
        (!prime_need_atom_has_observable_ref(candidate) &&
         atom_is_constructor_normal_form(frame->space, a, candidate, frame->fuel))) {
        bool defer = false;
        if (he_inert_result_cast(frame->space, a, frame->type, seed,
                frame->preserve_bindings, &frame->child, &defer)) {
            he_canonical_publish(frame, &frame->child, false);
            he_canonical_pop();
            return;
        }
        if (!defer) {
            if (preview->kind == ATOM_EXPR && preview->expr.len &&
                (!frame->type || eval_atom_type_demand(a, candidate,
                    frame->type) == HE_TYPE_INTERPRET))
                he_mark_normal_answers_of(a, candidate, &frame->work, 0u);
            he_canonical_publish(frame, &frame->work, false);
            he_canonical_pop();
            return;
        }
    }
    frame->phase = 1u;
    if (frame->answers_as_expression) {
        /* Preserve the same alternatives as a single-equation return.
         * Selection belongs to the invocation after the pending cast. */
        he_canonical_tail_push(frame, frame->atom, candidate, frame->type,
                               &seed->env, &frame->child);
        return;
    }
    he_canonical_push(HE_CANONICAL_CALLER, frame->space, a,
        outcome_atom_materialize_variant_only(a, seed), frame->type,
        frame->fuel, &seed->env, frame->preserve_bindings,
        he_relay_sink(frame, &frame->child));
}

/* The frame every let and chain binding resumes: part of the driver's
 * dispatch, not a call from it. */
static inline __attribute__((always_inline)) void he_canonical_resume_bind(
    HeCanonicalFrame *frame) {
    Arena *a = frame->arena;
    if (frame->phase) {
        he_frame_mark_answers(frame, &frame->child);
        he_relay_finish(frame, &frame->child, false, true);
        he_canonical_pop();
        return;
    }
    if (!eval_completion_step()) {
        he_canonical_pop();
        return;
    }
    if (frame->place_scope != 0u) {
        if (frame->atom && frame->atom->kind == ATOM_VAR) {
            Atom *bound = he_canonical_place_lookup(
                g_he_canonical_driver, frame->place_scope, frame->atom->var_id);
            if (bound)
                frame->atom = bound;
        }
        if (frame->type && atom_has_vars(frame->type))
            frame->type = he_canonical_place_materialize(
                g_he_canonical_driver, frame->place_scope, a, frame->type);
    }
    /* With neither a type nor bindings the public typed wrapper is the
     * ordinary bind operation, in the same step. */
    if (frame->typed && !frame->type && bindings_logically_empty(&frame->env))
        frame->typed = false;
    if (frame->typed) {
        frame->atom = bindings_apply_if_vars(&frame->env, a, frame->atom);
        if (frame->type)
            frame->type = bindings_apply_if_vars(&frame->env, a, frame->type);
        if (frame->fuel == 0) {
            eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_FUEL);
            he_canonical_pop();
            return;
        }
    } else if (frame->fuel == 0 && frame->atom->kind == ATOM_EXPR &&
               frame->atom->expr.len)
        eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_FUEL);
    Atom *registered = registry_lookup_atom(frame->atom);
    if (registered) {
        outcome_set_add_move(frame->target, registered, &frame->env);
        he_canonical_pop();
        return;
    }
    frame->atom = materialize_runtime_token(frame->space, a, frame->atom);
    Atom *type = frame->type ? frame->type : atom_undefined_type(a);
    HeTypeDemand demand = frame->typed
        ? eval_atom_type_demand(a, frame->atom, type) : HE_TYPE_INTERPRET;
    bool has_place_vars = frame->place_scope != 0u &&
        frame->atom->kind == ATOM_EXPR && atom_has_vars(frame->atom);
    if (atom_is_he_evaluated(frame->atom)) {
        Atom *mat = has_place_vars
            ? he_canonical_place_materialize(
                  g_he_canonical_driver, frame->place_scope, a, frame->atom)
            : frame->atom;
        if (mat == frame->atom) {
            he_answer_evaluated(frame, frame->atom, frame->typed ? type : NULL,
                frame->typed, &frame->env, frame->target);
            he_canonical_pop();
            return;
        }
        frame->atom = mat;
        demand = frame->typed
            ? eval_atom_type_demand(a, frame->atom, type) : HE_TYPE_INTERPRET;
        has_place_vars = frame->place_scope != 0u &&
            frame->atom->kind == ATOM_EXPR && atom_has_vars(frame->atom);
    }
    bool kept = atom_is_legacy_empty_or_error(frame->atom) ||
        demand == HE_TYPE_KEEP || frame->atom->kind == ATOM_VAR ||
        (!frame->typed && !has_place_vars &&
         atom_eval_is_immediate_value(frame->atom, frame->fuel));
    bool normal = !kept && !has_place_vars &&
        atom_is_symbol_id(type, g_builtin_syms.undefined_type) &&
        eval_has_normal_constructor_value(frame->space, a, frame->atom, frame->fuel);
    if (kept || normal ||
        (!has_place_vars && demand == HE_TYPE_INTERPRET &&
         he_value_certified(frame->space, frame->fuel, frame->atom,
             frame->typed ? type : NULL))) {
        if (has_place_vars)
            frame->atom = he_canonical_place_materialize(
                g_he_canonical_driver, frame->place_scope, a, frame->atom);
        outcome_set_add_move(frame->target,
            kept ? frame->atom : normal ? he_normal_value(a, frame->atom)
                : he_answer_as_value(a, frame->atom),
            &frame->env);
        he_canonical_pop();
    } else if (demand == HE_TYPE_CAST) {
        if (has_place_vars)
            frame->atom = he_canonical_place_materialize(
                g_he_canonical_driver, frame->place_scope, a, frame->atom);
        type_cast_outcomes(frame->space, a, frame->atom, type,
            &frame->env, frame->target);
        he_canonical_pop();
    } else {
        frame->phase = 1u;
        HeCanonicalFrame *call = he_canonical_push(HE_CANONICAL_CALL, frame->space, a,
            frame->atom, frame->typed ? type : NULL,
            frame->fuel > 0 ? frame->fuel - 1 : frame->fuel,
            &frame->env, true, he_relay_sink(frame, &frame->child));
        if (call)
            call->query_closed |= frame->query_closed;
    }
}

/* Atom publication delimits the logical frontier. This is the ResultSet
 * observation of evaluation, rather than the binding-producing operation. */
static void he_canonical_resume_evaluate(HeCanonicalFrame *frame) {
    Arena *a = frame->arena;
    Bindings empty;
    bindings_init(&empty);
    if (frame->phase) {
        if (he_retained_execution_active())
            he_canonical_frontier_publish(frame, &frame->child, false, true, true);
        else {
            outcome_set_normalize_visible_frontier(a, &frame->child);
            he_canonical_evaluate_publish_range(frame, 0u, frame->child.len);
        }
        he_canonical_pop();
        return;
    }
    if (!eval_completion_step()) {
        he_canonical_pop();
        return;
    }
    if (frame->fuel == 0) {
        eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_FUEL);
        he_canonical_pop();
        return;
    }
    if (frame->place_scope != 0u) {
        if (frame->atom && frame->atom->kind == ATOM_VAR) {
            Atom *bound = he_canonical_place_lookup(
                g_he_canonical_driver, frame->place_scope, frame->atom->var_id);
            if (bound)
                frame->atom = bound;
        }
        if (frame->type && atom_has_vars(frame->type))
            frame->type = he_canonical_place_materialize(
                g_he_canonical_driver, frame->place_scope, a, frame->type);
    }
    Atom *registered = registry_lookup_atom(frame->atom);
    if (registered) {
        outcome_set_add(frame->target, registered, &empty);
        he_canonical_pop();
        return;
    }
    frame->atom = materialize_runtime_token(frame->space, a, frame->atom);
    Atom *type = frame->type ? frame->type : atom_undefined_type(a);
    HeTypeDemand demand = eval_atom_type_demand(a, frame->atom, type);
    bool has_place_vars = frame->place_scope != 0u &&
        frame->atom->kind == ATOM_EXPR && atom_has_vars(frame->atom);
    if (atom_is_he_evaluated(frame->atom)) {
        Atom *mat = has_place_vars
            ? he_canonical_place_materialize(
                  g_he_canonical_driver, frame->place_scope, a, frame->atom)
            : frame->atom;
        if (mat == frame->atom) {
            he_answer_evaluated(frame, frame->atom, type, true, &empty,
                frame->target);
            he_canonical_pop();
            return;
        }
        frame->atom = mat;
        demand = eval_atom_type_demand(a, frame->atom, type);
        has_place_vars = frame->place_scope != 0u &&
            frame->atom->kind == ATOM_EXPR && atom_has_vars(frame->atom);
    }
    bool kept = atom_is_legacy_empty_or_error(frame->atom) ||
        demand == HE_TYPE_KEEP || frame->atom->kind == ATOM_VAR;
    bool normal = !kept && !has_place_vars &&
        atom_is_symbol_id(type, g_builtin_syms.undefined_type) &&
        eval_has_normal_constructor_value(frame->space, a, frame->atom, frame->fuel);
    if (kept || normal ||
        (!has_place_vars && demand == HE_TYPE_INTERPRET &&
         he_value_certified(frame->space, frame->fuel, frame->atom, type))) {
        if (has_place_vars)
            frame->atom = he_canonical_place_materialize(
                g_he_canonical_driver, frame->place_scope, a, frame->atom);
        outcome_set_add(frame->target,
            kept ? frame->atom : normal ? he_normal_value(a, frame->atom)
                : he_answer_as_value(a, frame->atom), &empty);
        he_canonical_pop();
    } else if (demand == HE_TYPE_CAST) {
        if (has_place_vars)
            frame->atom = he_canonical_place_materialize(
                g_he_canonical_driver, frame->place_scope, a, frame->atom);
        ResultSet cast;
        result_set_init(&cast);
        type_cast_fn(frame->space, a, frame->atom, type, frame->fuel, &cast);
        for (CettaCount i = 0u; i < cast.len; i++)
            outcome_set_add(frame->target, cast.items[i], &empty);
        result_set_free(&cast);
        he_canonical_pop();
    } else {
        frame->phase = 1u;
        he_canonical_push(HE_CANONICAL_CALL, frame->space, a,
            frame->atom, type, frame->fuel > 0 ? frame->fuel - 1 : frame->fuel,
            NULL, frame->preserve_bindings, &frame->child);
    }
}

static void he_canonical_resume_caller(HeCanonicalFrame *frame) {
    Arena *a = frame->arena;
    if (frame->phase) {
        he_relay_finish(frame, &frame->child, false, true);
        he_canonical_pop();
        return;
    }
    frame->phase = 1u;
    if (frame->place_scope != 0u) {
        if (frame->atom && frame->atom->kind == ATOM_VAR) {
            Atom *bound = he_canonical_place_lookup(
                g_he_canonical_driver, frame->place_scope, frame->atom->var_id);
            if (bound)
                frame->atom = bound;
        }
        if (frame->type && atom_has_vars(frame->type))
            frame->type = he_canonical_place_materialize(
                g_he_canonical_driver, frame->place_scope, a, frame->type);
    }
    Atom *applied = bindings_apply_if_vars(&frame->env, a, frame->atom);
    bool has_place_vars = frame->place_scope != 0u &&
        applied && applied->kind == ATOM_EXPR && atom_has_vars(applied);
    if (atom_is_he_evaluated(applied)) {
        Atom *mat = has_place_vars
            ? he_canonical_place_materialize(
                  g_he_canonical_driver, frame->place_scope, a, applied)
            : applied;
        if (mat == applied) {
            he_answer_evaluated(frame, applied, frame->type, true, &frame->env,
                he_relay_sink(frame, &frame->child));
            return;
        }
        applied = mat;
        has_place_vars = frame->place_scope != 0u &&
            applied && applied->kind == ATOM_EXPR && atom_has_vars(applied);
    }
    bool direct = !frame->type || atom_is_symbol_id(frame->type, g_builtin_syms.undefined_type);
    if (!has_place_vars && !frame->preserve_bindings &&
        bindings_logically_empty(&frame->env) && direct) {
        CettaCallOutcome producer;
        bool handled = !prime_need_atom_has_observable_ref(applied) &&
            eval_native_application_on(frame->space, a, applied,
                &frame->env, frame->fuel, EVAL_NATIVE_UNTYPED_IMMEDIATE_ARGUMENTS,
                &producer);
        Atom *value = NULL;
        if (handled && sequence_native_call(frame->space, a, producer, false,
                frame->type, &frame->env, he_relay_sink(frame, &frame->child),
                &value))
            return;
        if (value && (value->kind != ATOM_EXPR || atom_eq(value, applied))) {
            if (!atom_is_legacy_empty_sentinel(value))
                outcome_set_add(he_relay_sink(frame, &frame->child),
                    value, &frame->env);
            return;
        }
        if (value)
            applied = value;
        if (atom_eval_is_immediate_value(applied, frame->fuel)) {
            outcome_set_add(he_relay_sink(frame, &frame->child),
                applied, &frame->env);
            return;
        }
    }
    HeCanonicalFrame *bind = he_canonical_push(HE_CANONICAL_BIND,
        frame->space, a, applied, frame->type, frame->fuel,
        &frame->env, true, he_relay_sink(frame, &frame->child));
    if (bind) {
        bind->typed = true;
        bind->query_closed |= frame->query_closed;
    }
}

static bool he_canonical_control_schedule(Space *s, Arena *a, Atom *atom,
    Atom *type, Atom *source, int fuel, const Bindings *env,
    bool preserve, bool query_closed, bool direct_source, OutcomeSet *os) {
    if (!g_he_canonical_driver || !he_canonical_enabled())
        return false;
    HeCanonicalFrame *frame = he_canonical_push(HE_CANONICAL_CONTROL,
        s, a, atom, type, fuel, env, preserve, os);
    if (frame) {
        cetta_control_operation_decode(atom_head_symbol_id(atom), expr_nargs(atom),
            &frame->control, &g_builtin_syms);
        frame->live[0] = source;
        frame->query_closed |= query_closed;
        frame->selected = direct_source;
    }
    return true;
}

static bool he_canonical_state_schedule(Space *s, Arena *a, Atom *atom,
    int fuel, const Bindings *env, bool preserve, OutcomeSet *os) {
    if (!g_he_canonical_driver || !he_canonical_enabled())
        return false;
    he_canonical_push(HE_CANONICAL_STATE, s, a, atom, NULL,
        fuel, env, preserve, os);
    return true;
}

/* new-state on code: its answers, each a state (he_new_state_apply). */
static void he_canonical_resume_new_state(HeCanonicalFrame *frame) {
    if (!frame->phase) {
        frame->phase = 1u;
        he_canonical_push(HE_CANONICAL_BIND, frame->space, frame->arena,
            expr_arg(frame->atom, 0u), NULL, frame->fuel, NULL, true, &frame->child);
    } else if (frame->index < frame->child.len) {
        Outcome *answer = &frame->child.items[frame->index++];
        he_new_state_answer(frame->space, frame->arena, frame->atom,
            outcome_atom_materialize(frame->arena, answer), &answer->env,
            &frame->env, frame->preserve_bindings, frame->target);
    } else {
        he_canonical_pop();
    }
}

static void he_canonical_resume_state(HeCanonicalFrame *frame) {
    if (__builtin_expect(g_he_hoist_active_count != 0u, 0))
        g_he_hoist_impure_clock++;
    Arena *a = frame->arena;
    if (atom_head_symbol_id(frame->atom) == g_builtin_syms.new_state) {
        he_canonical_resume_new_state(frame);
        return;
    }
    if (!frame->phase) {
        frame->phase = 1u;
        /* The single literal answer has no child environment. Preserve
         * every evaluation step under a fuel limit. */
        Atom *ref = expr_arg(frame->atom, 0u);
        Atom *known = frame->fuel < 0
            ? he_known_state_reference(frame->space, ref) : NULL;
        if (known) {
            Bindings empty;
            bindings_init(&empty);
            outcome_set_add(&frame->child, known, &empty);
        } else {
            Atom *formal = he_state_reference_formal(frame->space, a, frame->atom);
            HeCanonicalFrame *bind = he_canonical_push(HE_CANONICAL_BIND, frame->space, a,
                ref, formal, frame->fuel, NULL, true, &frame->child);
            if (bind && formal)
                bind->typed = true;
            return;
        }
    }
    if (frame->phase == 2u) {
        Outcome *reference = &frame->child.items[frame->index];
        if (frame->path_index < frame->work.len) {
            Outcome *value = &frame->work.items[frame->path_index++];
            BindingsBuilder builder;
            if (!bindings_builder_init(&builder, &reference->env))
                return;
            BindingsMergeAttempt attempt;
            if (bindings_builder_merge_or_clone(&builder, &reference->env,
                    &value->env, &attempt)) {
                state_change_publish_value(frame->space, a, frame->atom,
                    frame->live[0], outcome_atom_materialize(a, value),
                    attempt.env, &frame->env, frame->preserve_bindings, false, frame->target);
                bindings_merge_attempt_finish(&builder, &attempt);
            }
            bindings_builder_free(&builder);
            return;
        }
        outcome_set_free(&frame->work);
        outcome_set_init(&frame->work);
        frame->live[0] = NULL;
        frame->index++;
        frame->phase = 1u;
    }
    if (frame->index >= frame->child.len) {
        he_canonical_pop();
        return;
    }
    Outcome *reference = &frame->child.items[frame->index];
    Atom *state_ref = resolve_registry_refs(a,
        outcome_atom_materialize(a, reference));
    if (atom_is_legacy_empty_or_error(state_ref)) {
        if (atom_is_error(state_ref))
            outcome_set_add_prefixed(a, frame->target, state_ref, &reference->env,
                                     &frame->env, frame->preserve_bindings);
        frame->index++;
        return;
    }
    if (state_ref->kind != ATOM_GROUNDED || state_ref->ground.gkind != GV_STATE) {
        Atom *error = atom_head_symbol_id(frame->atom) == g_builtin_syms.get_state &&
            expr_arg(frame->atom, 0u)->kind == ATOM_EXPR
            ? he_state_reference_error(a, frame->atom, state_ref)
            : state_bad_arg_type_error(frame->space, a, frame->atom, 1, state_ref);
        outcome_set_add_prefixed(a, frame->target, error, &reference->env,
                                 &frame->env, frame->preserve_bindings);
        frame->index++;
        return;
    }
    if (atom_head_symbol_id(frame->atom) == g_builtin_syms.get_state) {
        StateCell *cell = payload_resolve_state_read(state_ref->ground.ptr);
        __attribute__((cleanup(state_target_guard_leave)))
        StateTargetGuard read_target = {0};
        state_target_guard_enter(&read_target, cell);
        Atom *value = eval_state_read_value(a, cell);
        if (value && !he_state_value_cast(frame->space, a, cell, value,
                &reference->env, &frame->env, frame->preserve_bindings, frame->target))
            outcome_set_add_prefixed(a, frame->target, value,
                &reference->env, &frame->env, frame->preserve_bindings);
        frame->index++;
        return;
    }
    StateCell *cell = payload_resolve_state_write(a, state_ref->ground.ptr);
    if (!cell) {
        outcome_set_add_prefixed(a, frame->target, atom_error(a, frame->atom,
            atom_symbol(a, "PayloadIsolationFailed")), &reference->env,
            &frame->env, frame->preserve_bindings);
        frame->index++;
        return;
    }
    frame->live[0] = atom_state(a, cell);
    Atom *value_source = bindings_apply_if_vars(&reference->env, a,
        expr_arg(frame->atom, 1u));
    frame->path_index = 0u;
    frame->phase = 2u;
    he_canonical_push(HE_CANONICAL_BIND, frame->space, a,
        value_source, NULL, frame->fuel, NULL, true, &frame->work);
}

/* let, case, switch and match are functions whose range is %Undefined%, which
 * says nothing about their result: as HE-fixed #1154 has it, the type the
 * form is expected at applies to the body. Rust HE main, which he-compat
 * keeps, evaluates the body with no type. */
static Atom *he_canonical_undefined_range_demand(const HeCanonicalFrame *frame) {
    if (!frame->type ||
        atom_is_symbol_id(frame->type, g_builtin_syms.undefined_type))
        return NULL;
    if (active_profile_uses_rust_he_compat_semantics() && !eval_he_dtt_active())
        return NULL;
    return frame->type;
}

static bool he_hoist_atom_is_ground_value(
    const Atom *atom, unsigned depth, uint32_t *budget) {
    if (!atom || depth > 128u || !budget || *budget == 0u)
        return false;
    (*budget)--;
    switch (atom->kind) {
    case ATOM_SYMBOL:
        return true;
    case ATOM_GROUNDED:
        switch (atom->ground.gkind) {
        case GV_INT:
        case GV_FLOAT:
        case GV_BOOL:
        case GV_STRING:
        case GV_BIGINT:
        case GV_RATIONAL:
            return true;
        default:
            return false;
        }
    case ATOM_VAR:
        return false;
    case ATOM_EXPR:
        for (CettaExprLen i = 0u; i < atom->expr.len; i++) {
            if (!he_hoist_atom_is_ground_value(
                    atom->expr.elems[i], depth + 1u, budget))
                return false;
        }
        return true;
    }
    return false;
}

static bool he_hoist_collect_pattern_vars(
    const Atom *pat, VarId *vars, size_t *len, size_t cap, unsigned depth) {
    if (!pat || depth > 64u)
        return false;
    if (pat->kind == ATOM_VAR) {
        if (var_id_is_none(pat->var_id))
            return false;
        for (size_t i = 0u; i < *len; i++) {
            if (var_id_eq(vars[i], pat->var_id))
                return true;
        }
        if (*len >= cap)
            return false;
        vars[(*len)++] = pat->var_id;
        return true;
    }
    if (pat->kind == ATOM_EXPR) {
        for (CettaExprLen i = 0u; i < pat->expr.len; i++) {
            if (!he_hoist_collect_pattern_vars(
                    pat->expr.elems[i], vars, len, cap, depth + 1u))
                return false;
        }
    }
    return true;
}

static bool he_hoist_head_is_pure_or_inert(
    Space *s, Atom *head, uint32_t nargs, bool allow_inert) {
    if (!head || head->kind != ATOM_SYMBOL)
        return false;
    SymbolId hid = head->sym_id;
    if (grounded_is_plain_scalar_tree_operator(head, nargs)) {
        bool defined = false;
        return space_query_effect_for_head(
                   s, hid, CETTA_RULE_SYNTAX_ORDINARY, &defined) ==
               CETTA_GSLT_QUERY_EFFECT_PURE;
    }
    if (hid == g_builtin_syms.if_text && nargs == 3u)
        return true;
    if (petta_semantics_form(hid) != PETTA_FORM_NONE ||
        is_grounded_op(hid) ||
        eval_is_reify_head(hid) ||
        hid == g_builtin_syms.let ||
        hid == g_builtin_syms.let_star ||
        hid == g_builtin_syms.case_text ||
        hid == g_builtin_syms.switch_text ||
        hid == g_builtin_syms.superpose ||
        hid == g_builtin_syms.empty ||
        hid == g_builtin_syms.eval ||
        hid == g_builtin_syms.chain ||
        hid == g_builtin_syms.quote ||
        hid == g_builtin_syms.unquote ||
        hid == g_builtin_syms.unify ||
        hid == g_builtin_syms.nop ||
        hid == g_builtin_syms.bind_bang ||
        hid == g_builtin_syms.new_state ||
        hid == g_builtin_syms.get_state ||
        hid == g_builtin_syms.change_state_bang) {
        return false;
    }
    bool defined = false;
    CettaGsltQueryEffect eff = space_query_effect_for_head(
        s, hid, CETTA_RULE_SYNTAX_ORDINARY, &defined);
    return eff == CETTA_GSLT_QUERY_EFFECT_PURE ||
           (allow_inert && eff == CETTA_GSLT_QUERY_EFFECT_INERT_SYMBOL);
}

/* An outer variable bound via an Atom-typed parameter or cons-atom can hold
 * an unevaluated expression such as (read-kb) that is syntactically ground
 * yet dynamically reads a space or mutable state when re-evaluated. */
static bool he_hoist_value_is_pure_ground(
    Space *s, const Atom *atom, unsigned depth, uint32_t *budget) {
    if (!atom || depth > 64u || !budget || *budget == 0u)
        return false;
    (*budget)--;
    switch (atom->kind) {
    case ATOM_SYMBOL:
        return true;
    case ATOM_GROUNDED: {
        uint32_t vb = 1u;
        return he_hoist_atom_is_ground_value(atom, 0u, &vb);
    }
    case ATOM_VAR:
        return false;
    case ATOM_EXPR: {
        if (atom->expr.len == 0u)
            return true;
        Atom *head = atom->expr.elems[0];
        CettaExprLen start = 0u;
        if (head && head->kind == ATOM_SYMBOL) {
            if (!he_hoist_head_is_pure_or_inert(
                    s, head, (uint32_t)(atom->expr.len - 1u), true))
                return false;
            start = 1u;
        }
        for (CettaExprLen i = start; i < atom->expr.len; i++) {
            if (!he_hoist_value_is_pure_ground(
                    s, atom->expr.elems[i], depth + 1u, budget))
                return false;
        }
        return true;
    }
    }
    return false;
}

static bool he_hoist_expr_is_pure_rec(
    Space *s, Arena *a, HeCanonicalFrame *frame, const Atom *expr,
    const VarId *bound_vars, size_t bound_len,
    unsigned depth, uint32_t *budget) {
    if (!expr || depth > 64u || !budget || *budget == 0u)
        return false;
    (*budget)--;
    switch (expr->kind) {
    case ATOM_SYMBOL:
        return true;
    case ATOM_GROUNDED: {
        uint32_t vb = 1u;
        return he_hoist_atom_is_ground_value(expr, 0u, &vb);
    }
    case ATOM_VAR: {
        if (var_id_is_none(expr->var_id))
            return false;
        for (size_t i = 0u; i < bound_len; i++) {
            if (var_id_eq(bound_vars[i], expr->var_id))
                return false;
        }
        Atom *resolved = NULL;
        if (frame->place_scope != 0u && g_he_canonical_driver) {
            resolved = he_canonical_place_lookup(
                g_he_canonical_driver, frame->place_scope, expr->var_id);
        }
        if (!resolved && !he_environment_vacant(&frame->env)) {
            resolved = bindings_apply_if_vars(&frame->env, a, (Atom *)expr);
        }
        uint32_t vb = 512u;
        return resolved && resolved != expr && !atom_is_error(resolved) &&
               he_hoist_value_is_pure_ground(s, resolved, 0u, &vb);
    }
    case ATOM_EXPR: {
        if (expr->expr.len == 0u)
            return true;
        Atom *head = expr->expr.elems[0];
        if (!he_hoist_head_is_pure_or_inert(
                s, head, (uint32_t)(expr->expr.len - 1u), false))
            return false;
        for (CettaExprLen i = 1u; i < expr->expr.len; i++) {
            if (!he_hoist_expr_is_pure_rec(
                    s, a, frame, expr->expr.elems[i],
                    bound_vars, bound_len, depth + 1u, budget))
                return false;
        }
        return true;
    }
    }
    return false;
}

static bool he_canonical_hoist_admissible(
    Space *s, Arena *a, HeCanonicalFrame *frame,
    Atom *blist, CettaExprIndex next_idx, Atom *rhs) {
    if (!s || !a || !frame || !blist || blist->kind != ATOM_EXPR ||
        next_idx == 0u || !rhs || rhs->kind != ATOM_EXPR || rhs->expr.len == 0u)
        return false;
    VarId bound_vars[64];
    size_t bound_len = 0u;
    for (CettaExprIndex j = 0u; j < next_idx; j++) {
        Atom *p = blist->expr.elems[j];
        if (!p || p->kind != ATOM_EXPR || p->expr.len != 2u)
            return false;
        if (!he_hoist_collect_pattern_vars(
                p->expr.elems[0], bound_vars, &bound_len, 64u, 0u))
            return false;
    }
    uint32_t budget = 256u;
    return he_hoist_expr_is_pure_rec(
        s, a, frame, rhs, bound_vars, bound_len, 0u, &budget);
}

static HeCanonicalFrame *he_canonical_let_star_schedule_frame(Space *s, Arena *a,
    Atom *atom, Atom *type, CettaExprIndex index, int fuel, const Bindings *env,
    bool preserve, bool query_closed, CettaMamPlaceScope place_scope,
    OutcomeSet *os) {
    if (!g_he_canonical_driver || !he_canonical_enabled())
        return NULL;
    Atom *blist = expr_arg(atom, 0u);
    if (!blist || blist->kind != ATOM_EXPR || index >= blist->expr.len)
        return NULL;
    Atom *pair = blist->expr.elems[index];
    if (!pair || pair->kind != ATOM_EXPR || pair->expr.len != 2u)
        return NULL;
    HeCanonicalFrame *frame = he_canonical_push(HE_CANONICAL_CONTROL,
        s, a, atom, type, fuel, env, preserve, os);
    if (frame) {
        cetta_control_operation_decode(atom_head_symbol_id(atom), expr_nargs(atom),
            &frame->control, &g_builtin_syms);
        frame->live[0] = pair->expr.elems[1];
        frame->let_star_index = index;
        frame->place_scope = place_scope;
        frame->query_closed |= query_closed;
    }
    return frame;
}

static bool he_canonical_let_star_schedule(Space *s, Arena *a, Atom *atom,
    Atom *type, CettaExprIndex index, int fuel, const Bindings *env,
    bool preserve, bool query_closed, CettaMamPlaceScope place_scope,
    OutcomeSet *os) {
    if (!g_he_canonical_driver || !he_canonical_enabled())
        return false;
    Atom *blist = expr_arg(atom, 0u);
    if (!blist || blist->kind != ATOM_EXPR || index >= blist->expr.len)
        return false;
    Atom *pair = blist->expr.elems[index];
    if (!pair || pair->kind != ATOM_EXPR || pair->expr.len != 2u)
        return false;
    (void)he_canonical_let_star_schedule_frame(
        s, a, atom, type, index, fuel, env, preserve, query_closed,
        place_scope, os);
    return true;
}

static void he_canonical_let_star_schedule_next(
    HeCanonicalFrame *frame, Arena *a, Atom *blist,
    CettaExprIndex next_idx, CettaMamPlaceScope next_scope) {
    HeCanonicalFrame *child = he_canonical_let_star_schedule_frame(
        frame->space, a, frame->atom, frame->type, next_idx,
        frame->fuel, &frame->env, frame->preserve_bindings,
        frame->query_closed, next_scope, &frame->paths);
    if (!child || frame->child.len <= 1u)
        return;
    if (frame->hoist_state == 0u) {
        Atom *next_pair = blist->expr.elems[next_idx];
        if (he_canonical_hoist_admissible(
                frame->space, a, frame, blist, next_idx,
                next_pair->expr.elems[1])) {
            frame->hoist_state = 1u;
            frame->hoist_epoch = space_global_program_epoch();
            frame->hoist_impure_clock = g_he_hoist_impure_clock;
            if (!frame->hoist_active) {
                frame->hoist_active = true;
                g_he_hoist_active_count++;
            }
            child->hoist_parent = frame;
        } else {
            frame->hoist_state = 3u;
        }
    } else if (frame->hoist_state == 2u) {
        child->hoist_parent = frame;
    } else if (frame->hoist_state == 1u) {
        frame->hoist_state = 3u;
        frame->live[1] = NULL;
        if (frame->hoist_active) {
            frame->hoist_active = false;
            if (g_he_hoist_active_count > 0u)
                g_he_hoist_active_count--;
        }
    }
}

static void he_canonical_control_body_scoped(HeCanonicalFrame *frame,
    Atom *body, const Bindings *env, bool tail, Atom *type,
    CettaMamPlaceScope place_scope) {
    if (tail) {
        body = resolve_registry_refs(frame->arena, body);
        if (frame->fuel == 0) {
            eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_FUEL);
            return;
        }
    }
    const Bindings *source = &frame->env;
    Bindings merged;
    if (he_environment_vacant(source)) {
        source = env;
    } else if (!he_environment_vacant(env)) {
        bindings_init(&merged);
        if (!bindings_try_merge_live(&merged, source) ||
            !bindings_try_merge_live(&merged, env)) {
            bindings_free(&merged);
            return;
        }
        source = &merged;
    }
    HeCanonicalFrame *body_frame = he_canonical_push(
        tail ? HE_CANONICAL_CALL : HE_CANONICAL_CALLER,
        frame->space, frame->arena, body, type,
        tail && frame->fuel > 0 ? frame->fuel - 1 : frame->fuel,
        source, frame->preserve_bindings, &frame->paths);
    if (source == &merged) bindings_free(&merged);
    if (body_frame) {
        body_frame->place_scope = place_scope;
        if (tail) {
            body_frame->query_closed |= frame->query_closed;
            frame->tail_waiting = frame->index >= frame->child.len && !frame->head_index;
        }
    }
}

static void he_canonical_control_body(HeCanonicalFrame *frame,
    Atom *body, const Bindings *env, bool tail, Atom *type) {
    he_canonical_control_body_scoped(frame, body, env, tail, type, 0u);
}

typedef struct {
    OutcomeSet *set;
    CettaCount *position;
    CettaCount index;
    bool discard_drained;
} HeCanonicalConsumedSource;

/* A control's source frontier is closed before its bodies run. Once index
 * advances, that occurrence is never inspected again. The selected body or
 * published answer already owns what it needs; keep the publication frame's
 * environment and original call intact, but retire the consumed source slot.
 * A symbolic if retains its source until both alternatives are scheduled. */
static void he_canonical_consumed_source_release(HeCanonicalConsumedSource *source) {
    if (*source->position > source->index)
        outcome_free_fields(&source->set->items[source->index]);
    if (source->discard_drained && *source->position == source->set->len) {
        outcome_set_clear(source->set);
        *source->position = 0u;
    }
}

/* An if call with its condition's value: the call a NotReducible branch, or a
 * condition that is not a truth value, leaves unreduced. */
static Atom *he_canonical_if_call(Arena *a, Atom *call, Atom *condition) {
    Atom *elems[] = { call->expr.elems[0], condition, expr_arg(call, 1),
        expr_nargs(call) == 3u ? expr_arg(call, 2) : NULL };
    return atom_expr(a, elems, call->expr.len);
}

static void he_canonical_resume_control(HeCanonicalFrame *frame) {
    Arena *a = frame->arena;
    SymbolId head = atom_head_symbol_id(frame->atom);
    if (!frame->phase) {
        if (head == g_builtin_syms.let_star && frame->hoist_parent) {
            HeCanonicalFrame *hp = frame->hoist_parent;
            uint64_t prog_ep = space_global_program_epoch();
            if (hp->hoist_state == 2u && hp->live[1] &&
                hp->hoist_epoch == prog_ep) {
                Bindings empty;
                bindings_init(&empty);
                outcome_set_add(&frame->child, hp->live[1], &empty);
                frame->phase = 2u;
                frame->has_functions = false;
                frame->has_non_functions = true;
                return;
            }
            if (hp->hoist_state == 2u) {
                hp->hoist_state = 1u;
                hp->live[1] = NULL;
                hp->hoist_epoch = prog_ep;
                hp->hoist_impure_clock = g_he_hoist_impure_clock;
                if (!hp->hoist_active) {
                    hp->hoist_active = true;
                    g_he_hoist_active_count++;
                }
            }
        }
        frame->phase = 1u;
        bool refused = false;
        Atom *formal = head == g_builtin_syms.if_text
            ? he_if_condition_formal(frame->space, a, frame->atom, frame->live[0],
                                     frame->type, frame->fuel, &frame->env, frame->target, &refused)
            : NULL;
        if (refused) {
            he_canonical_pop();
            return;
        }
        bool observation = eval_is_reify_head(head);
        if (observation)
            frame->observation = eval_observation_demand_enter(
                (CettaObservationDemand){ .completion = CETTA_OBSERVATION_COMPLETE_BAG });
        else if (head == g_builtin_syms.let || head == g_builtin_syms.let_star ||
                 head == g_builtin_syms.if_text || head == g_builtin_syms.case_text ||
                 head == g_builtin_syms.switch_text)
            frame->observation = eval_observation_operand_enter();
        bool atoms_only = observation || head == g_builtin_syms.case_text ||
            head == g_builtin_syms.switch_text || head == g_builtin_syms.assert_text ||
            head == g_builtin_syms.nop || head == g_builtin_syms.bind_bang;
        /* Bindings made while evaluating the operand are kept only for a
         * consumer that reads them: the binding controls; case and switch,
         * whose patterns and branches see the scrutinee's bindings; and nop,
         * an ordinary function of its argument that drops only its value.
         * An observation, bind! and an assertion read the answers alone. */
        bool keeps_bindings = !atoms_only || head == g_builtin_syms.case_text ||
            head == g_builtin_syms.switch_text || head == g_builtin_syms.nop;
        HeCanonicalFrame *source = he_canonical_push(
            atoms_only ? HE_CANONICAL_EVALUATE : HE_CANONICAL_BIND,
            frame->space, a, frame->live[0], formal, frame->fuel, NULL,
            keeps_bindings, &frame->child);
        if (source && formal)
            source->typed = true;
        frame->condition_cast = formal != NULL;
        he_canonical_operand_started(frame, source);
        return;
    }
    eval_observation_demand_leave(&frame->observation);
    if (eval_is_reify_head(head)) {
        Atom **items = frame->child.len
            ? arena_alloc(a, sizeof(Atom *) * (size_t)frame->child.len) : NULL;
        CettaExprLen len = 0u;
        for (CettaCount i = 0u; i < frame->child.len; i++) {
            Atom *item = outcome_atom_materialize(a, &frame->child.items[i]);
            if (!atom_is_legacy_empty_sentinel(item))
                items[len++] = item;
        }
        Bindings empty;
        bindings_init(&empty);
        outcome_set_add(frame->target, atom_expr(a, items, len), &empty);
        he_canonical_pop();
        return;
    }
    if (head == g_builtin_syms.bind_bang) {
        if (eval_uses_fork_he_laws()) {
            for (CettaCount index = 0u; index < frame->child.len; index++) {
                Atom *value = outcome_atom_materialize(a, &frame->child.items[index]);
                if (!atom_is_legacy_empty_sentinel(value))
                    bind_publish_value(a, frame->atom, value,
                        &frame->env, frame->preserve_bindings, frame->target);
            }
        } else {
            Atom *first = frame->child.len
                ? outcome_atom_materialize(a, &frame->child.items[0]) : NULL;
            bind_publish_value(a, frame->atom, first,
                &frame->env, frame->preserve_bindings, frame->target);
        }
        he_canonical_pop();
        return;
    }
    /* HE's nop is a function that ignores its argument's value: one unit
     * for each answer of the argument, with that answer's bindings; an
     * error stays the error; no answers give none. */
    if (head == g_builtin_syms.nop) {
        for (CettaCount i = 0u; i < frame->child.len; i++) {
            Outcome *out = &frame->child.items[i];
            Atom *value = outcome_atom_materialize(a, out);
            if (atom_is_legacy_empty_sentinel(value))
                continue;
            outcome_set_add_prefixed(a, frame->target,
                atom_is_error(value) ? value : atom_unit(a), &out->env,
                &frame->env, frame->preserve_bindings);
        }
        he_canonical_pop();
        return;
    }
    if (head == g_builtin_syms.collapse_bind) {
        Bindings empty;
        bindings_init(&empty);
        Atom *result = atom_unit(a);
        if (head == g_builtin_syms.collapse_bind) {
            Atom **pairs = frame->child.len
                ? arena_alloc(a, sizeof(Atom *) * (size_t)frame->child.len) : NULL;
            CettaExprLen count = 0u;
            for (CettaCount i = 0u; i < frame->child.len; i++) {
                Outcome *out = &frame->child.items[i];
                Atom *value = outcome_atom_materialize(a, out);
                if (atom_is_legacy_empty_sentinel(value))
                    continue;
                Atom *capture = eval_uses_fork_he_laws()
                    ? he_capture_written_bindings(
                          a, expr_arg(frame->atom, 0u), &frame->env, &out->env)
                    : bindings_capture_value(a, &out->env);
                if (capture)
                    pairs[count++] = atom_expr2(a, value, capture);
            }
            result = atom_expr(a, pairs, count);
        }
        outcome_set_add_prefixed(a, frame->target, result, &empty,
            &frame->env, frame->preserve_bindings);
        he_canonical_pop();
        return;
    }
    if (head == g_builtin_syms.case_text && !frame->child.len) {
        Bindings empty;
        bindings_init(&empty);
        outcome_set_add(&frame->child, atom_empty(a), &empty);
    }
    if (frame->index >= frame->child.len) {
        he_canonical_publish(frame, &frame->paths, true);
        he_canonical_pop();
        return;
    }
    Outcome *source = &frame->child.items[frame->index];
    __attribute__((cleanup(he_canonical_consumed_source_release)))
    HeCanonicalConsumedSource consumed = {.set = &frame->child,
        .position = &frame->index, .index = frame->index};
    Atom *value = outcome_atom_materialize(a, source);
    bool single = frame->child.len == 1u;
    bool held_error = (head == g_builtin_syms.let ||
                       head == g_builtin_syms.let_star) &&
        atom_is_error(frame->live[0]) && eval_uses_fork_he_laws();
    if ((frame->control.operation == CETTA_CONTROL_SEQUENCE ||
         head == g_builtin_syms.let_star) && frame->phase == 1u) {
        if (head == g_builtin_syms.let_star &&
            frame->hoist_parent &&
            frame->hoist_parent->hoist_state == 1u) {
            HeCanonicalFrame *hp = frame->hoist_parent;
            CettaMamReadClock before = { hp->hoist_epoch };
            CettaMamReadClock after = { space_global_program_epoch() };
            bool has_effect = (g_he_hoist_impure_clock != hp->hoist_impure_clock);
            bool multiplicity_sensitive = (frame->child.len != 1u);
            bool cached = false;
            if (cetta_mam_hoist_admissible(
                    before, after, has_effect, multiplicity_sensitive)) {
                Outcome *o = &frame->child.items[0];
                Atom *v = outcome_atom_materialize(a, o);
                uint32_t budget = 4096u;
                if (he_environment_vacant(&o->env) && v &&
                    !atom_is_legacy_empty_sentinel(v) && !atom_is_error(v) &&
                    he_hoist_atom_is_ground_value(v, 0u, &budget)) {
                    hp->live[1] = v;
                    hp->hoist_epoch = after.reads;
                    hp->hoist_state = 2u;
                    cached = true;
                }
            }
            if (!cached) {
                hp->live[1] = NULL;
                hp->hoist_state = 3u;
            }
            if (hp->hoist_active) {
                hp->hoist_active = false;
                if (g_he_hoist_active_count > 0u)
                    g_he_hoist_active_count--;
            }
        }
        frame->has_functions = frame->child.len > 0u;
        for (CettaCount i = 0u; i < frame->child.len; i++) {
            Atom *candidate = outcome_atom_materialize(a, &frame->child.items[i]);
            bool error = !held_error && atom_is_error(candidate);
            frame->has_functions &= error;
            frame->has_non_functions |= !error && !atom_is_legacy_empty_sentinel(candidate);
        }
        frame->phase = 2u;
    }
    if (head == g_builtin_syms.let_star) {
        frame->index++;
        if (atom_is_legacy_empty_sentinel(value))
            return;
        if (frame->has_functions) {
            Bindings empty;
            bindings_init(&empty);
            outcome_set_add(&frame->paths, value, &empty);
            return;
        }
        Atom *blist = expr_arg(frame->atom, 0u);
        Atom *body = expr_arg(frame->atom, 1u);
        Atom *pair = blist->expr.elems[frame->let_star_index];
        Atom *raw_pattern = pair->expr.elems[0];
        Atom *pattern = frame->place_scope != 0u
            ? he_canonical_place_materialize(
                  g_he_canonical_driver, frame->place_scope, a, raw_pattern)
            : raw_pattern;
        bool use_places = g_he_canonical_driver &&
            g_he_canonical_driver->place_gc_linked &&
            he_environment_vacant(&source->env) &&
            !atom_has_vars(value) &&
            (!frame->preserve_bindings || frame->query_closed) &&
            atom_head_symbol_id(body) != g_builtin_syms.collapse_bind &&
            !(active_eval_session()->profile == cetta_profile_he_compat() &&
              ((frame->atom->structural_facts & ATOM_STRUCTURAL_HAS_HE_EVALUATED) != 0u ||
               atom_is_he_evaluated(body)));
        if (use_places && pattern->kind == ATOM_VAR) {
            CettaMamPlaceScope next_scope = 0u;
            if (he_canonical_place_bind_one(
                    g_he_canonical_driver, frame->place_scope,
                    pattern, value, &next_scope)) {
                CettaExprIndex next_idx = frame->let_star_index + 1u;
                if (next_idx >= blist->expr.len) {
                    Bindings empty;
                    bindings_init(&empty);
                    he_canonical_control_body_scoped(
                        frame, body, &empty, single,
                        he_canonical_undefined_range_demand(frame), next_scope);
                    return;
                }
                Atom *next_pair = blist->expr.elems[next_idx];
                if (next_pair->kind != ATOM_EXPR || next_pair->expr.len != 2u) {
                    Atom *rest = atom_expr_suffix(a, blist, next_idx);
                    Atom *rem = atom_expr3(a,
                        atom_symbol_id(a, g_builtin_syms.let_star), rest, body);
                    rem = he_canonical_place_materialize(
                        g_he_canonical_driver, next_scope, a, rem);
                    Bindings empty;
                    bindings_init(&empty);
                    outcome_set_add(&frame->paths,
                        atom_error(a, rem, atom_string(a, HE_LET_STAR_PAIRS_ERROR)),
                        &empty);
                    return;
                }
                if (single) {
                    frame->place_scope = next_scope;
                    frame->let_star_index = next_idx;
                    frame->phase = 0u;
                    frame->index = 0u;
                    frame->has_functions = false;
                    frame->has_non_functions = false;
                    frame->hoist_parent = NULL;
                    frame->hoist_state = 0u;
                    frame->live[1] = NULL;
                    if (frame->hoist_active) {
                        frame->hoist_active = false;
                        if (g_he_hoist_active_count > 0u)
                            g_he_hoist_active_count--;
                    }
                    outcome_set_clear(&frame->child);
                    frame->live[0] = next_pair->expr.elems[1];
                    return;
                }
                he_canonical_let_star_schedule_next(
                    frame, a, blist, next_idx, next_scope);
                return;
            }
        }
        /* Structural pattern, multi-witness space pattern, open value, or
         * preserve_bindings fallback. */
        if (!frame->work.len && pattern->kind != ATOM_VAR &&
            (atom_has_identity_grounded(value) || atom_has_identity_grounded(pattern))) {
            __attribute__((cleanup(binding_set_free))) BindingSet paths = {0};
            if (he_space_matches(a, value, pattern, &source->env, &paths)) {
                if (!paths.len) return;
                for (CettaCount i = 0u; i < paths.len; ++i)
                    outcome_set_add_move(&frame->work, value, &paths.items[i]);
            }
        }
        bool witnessed = frame->work.len != 0u;
        const Bindings *seed = &source->env;
        if (witnessed) {
            single &= frame->work.len == 1u;
            seed = &frame->work.items[frame->path_index++].env;
            if (frame->path_index < frame->work.len)
                --frame->index;
        }
        BindingsBuilder matched;
        bool ready = bindings_builder_init(&matched, seed);
        if (witnessed && frame->path_index == frame->work.len) {
            outcome_set_clear(&frame->work);
            frame->path_index = 0u;
        }
        if (!ready) return;
        bool admitted = witnessed || (pattern->kind == ATOM_VAR
            ? bindings_builder_add_var_fresh(&matched, pattern, value)
            : match_atoms_builder(value, pattern, &matched, a));
        if (admitted) {
            const Bindings *bb = bindings_builder_bindings(&matched);
            CettaExprIndex next_idx = frame->let_star_index + 1u;
            CettaMamPlaceScope next_scope = 0u;
            if (use_places && !witnessed &&
                he_canonical_place_bind_from_bindings(
                    g_he_canonical_driver, frame->place_scope, bb, &next_scope)) {
                bindings_builder_free(&matched);
                if (next_idx >= blist->expr.len) {
                    Bindings empty;
                    bindings_init(&empty);
                    he_canonical_control_body_scoped(
                        frame, body, &empty, single,
                        he_canonical_undefined_range_demand(frame), next_scope);
                    return;
                }
                Atom *next_pair = blist->expr.elems[next_idx];
                if (next_pair->kind != ATOM_EXPR || next_pair->expr.len != 2u) {
                    Atom *rest = atom_expr_suffix(a, blist, next_idx);
                    Atom *rem = atom_expr3(a,
                        atom_symbol_id(a, g_builtin_syms.let_star), rest, body);
                    rem = he_canonical_place_materialize(
                        g_he_canonical_driver, next_scope, a, rem);
                    Bindings empty;
                    bindings_init(&empty);
                    outcome_set_add(&frame->paths,
                        atom_error(a, rem, atom_string(a, HE_LET_STAR_PAIRS_ERROR)),
                        &empty);
                    return;
                }
                if (single) {
                    frame->place_scope = next_scope;
                    frame->let_star_index = next_idx;
                    frame->phase = 0u;
                    frame->index = 0u;
                    frame->has_functions = false;
                    frame->has_non_functions = false;
                    frame->hoist_parent = NULL;
                    frame->hoist_state = 0u;
                    frame->live[1] = NULL;
                    if (frame->hoist_active) {
                        frame->hoist_active = false;
                        if (g_he_hoist_active_count > 0u)
                            g_he_hoist_active_count--;
                    }
                    outcome_set_clear(&frame->child);
                    frame->live[0] = next_pair->expr.elems[1];
                    return;
                }
                he_canonical_let_star_schedule_next(
                    frame, a, blist, next_idx, next_scope);
                return;
            }
            Atom *cont = body;
            if (next_idx < blist->expr.len) {
                Atom *rest = atom_expr_suffix(a, blist, next_idx);
                cont = atom_expr3(a, atom_symbol_id(a, g_builtin_syms.let_star),
                                  rest, body);
            }
            if (frame->place_scope != 0u)
                cont = he_canonical_place_materialize(
                    g_he_canonical_driver, frame->place_scope, a, cont);
            Bindings visible;
            if (bindings_project_body_visible_env(a, cont, bb, &visible)) {
                bool preserve_eval_compat = next_idx >= blist->expr.len &&
                    atom_is_he_evaluated(body) &&
                    active_eval_session()->profile == cetta_profile_he_compat();
                cont = bindings_apply_projected_body_visible(&visible, a, cont);
                if (preserve_eval_compat && cont && cont->kind == ATOM_EXPR &&
                    !atom_is_he_evaluated(cont))
                    cont = atom_he_evaluated_copy(a, cont);
                Bindings empty;
                bindings_init(&empty);
                bool collapse_retained =
                    (atom_head_symbol_id(body) == g_builtin_syms.collapse_bind ||
                     atom_head_symbol_id(cont) == g_builtin_syms.collapse_bind) &&
                    pattern->kind == ATOM_VAR &&
                    (atom_eval_is_immediate_value(frame->live[0], frame->fuel) ||
                     !he_environment_vacant(&frame->env));
                bool retained = !single || collapse_retained ||
                    (frame->preserve_bindings && !frame->query_closed);
                he_canonical_control_body(
                    frame, cont, retained ? bb : &empty, single,
                    he_canonical_undefined_range_demand(frame));
                bindings_free(&visible);
            }
        }
        bindings_builder_free(&matched);
        return;
    }
    if (head == g_builtin_syms.case_text || head == g_builtin_syms.switch_text) {
        frame->index++;
        /* switch takes its scrutinee as an evaluated argument
         * (-> %Undefined% Expression %Undefined%): an error there is the
         * switch's answer, as an argument error is any call's.  case reads
         * its scrutinee's answers as data, errors included. */
        if (head == g_builtin_syms.switch_text && atom_is_error(value)) {
            outcome_set_add_prefixed(a, &frame->paths, value, &source->env,
                &frame->env, frame->preserve_bindings);
            return;
        }
        Atom *branches = expr_arg(frame->atom, 1);
        for (CettaExprIndex i = 0u; branches->kind == ATOM_EXPR &&
                i < branches->expr.len; i++) {
            Atom *branch = branches->expr.elems[i];
            if (branch->kind != ATOM_EXPR || branch->expr.len != 2u)
                continue;
            /* Two literal truth values can neither introduce a binding
             * nor affect a later trial. Keep the original continuation,
             * including its return demand and the caller's environment. */
            Atom *pattern = frame->place_scope != 0u
                ? he_canonical_place_materialize(
                      g_he_canonical_driver, frame->place_scope, a,
                      branch->expr.elems[0])
                : branch->expr.elems[0];
            if (pattern->kind == ATOM_GROUNDED && pattern->ground.gkind == GV_BOOL &&
                value->kind == ATOM_GROUNDED && value->ground.gkind == GV_BOOL &&
                he_environment_vacant(&source->env)) {
                if (!atom_eq(pattern, value))
                    continue;
                he_canonical_control_body_scoped(frame, branch->expr.elems[1],
                    &source->env, single,
                    he_canonical_undefined_range_demand(frame),
                    frame->place_scope);
                return;
            }
            Atom *arm_body = branch->expr.elems[1];
            bool case_use_places = g_he_canonical_driver &&
                g_he_canonical_driver->place_gc_linked &&
                he_environment_vacant(&source->env) &&
                !atom_has_vars(value) &&
                (!frame->preserve_bindings || frame->query_closed) &&
                atom_head_symbol_id(arm_body) !=
                    g_builtin_syms.collapse_bind &&
                !(active_eval_session()->profile == cetta_profile_he_compat() &&
                  (atom_is_he_evaluated(arm_body) ||
                   (arm_body->structural_facts &
                    ATOM_STRUCTURAL_HAS_HE_EVALUATED) != 0u));
            if (case_use_places && pattern->kind == ATOM_VAR) {
                CettaMamPlaceScope arm_scope = 0u;
                if (he_canonical_place_bind_one(
                        g_he_canonical_driver, frame->place_scope,
                        pattern, value, &arm_scope)) {
                    Bindings empty;
                    bindings_init(&empty);
                    he_canonical_control_body_scoped(
                        frame, branch->expr.elems[1], &empty, single,
                        he_canonical_undefined_range_demand(frame), arm_scope);
                    break;
                }
            }
            /* Each branch is tried under the scrutinee's bindings, which
             * constrain its pattern as well as its body; a failed attempt
             * leaves the next one's start as it was. */
            BindingsBuilder matched;
            if (!bindings_builder_init(&matched, &source->env))
                return;
            bool match = eval_case_match_builder(pattern, value, &matched, a);
            if (match) {
                const Bindings *env = bindings_builder_bindings(&matched);
                CettaMamPlaceScope arm_scope = 0u;
                if (case_use_places &&
                    he_canonical_place_bind_from_bindings(
                        g_he_canonical_driver, frame->place_scope, env, &arm_scope)) {
                    Bindings empty;
                    bindings_init(&empty);
                    he_canonical_control_body_scoped(
                        frame, branch->expr.elems[1], &empty, single,
                        he_canonical_undefined_range_demand(frame), arm_scope);
                } else {
                    Atom *body = branch->expr.elems[1];
                    if (frame->place_scope != 0u)
                        body = he_canonical_place_materialize(
                            g_he_canonical_driver, frame->place_scope, a, body);
                    body = bindings_apply_if_vars(env, a, body);
                    Bindings empty;
                    bindings_init(&empty);
                    bool retained = !single ||
                        atom_head_symbol_id(body) == g_builtin_syms.collapse_bind ||
                        (frame->preserve_bindings && !frame->query_closed);
                    he_canonical_control_body(frame, body, retained ? env : &empty,
                        single, he_canonical_undefined_range_demand(frame));
                }
            }
            bindings_builder_free(&matched);
            if (match)
                break;
        }
        return;
    }
    if (head == g_builtin_syms.assert_text) {
        frame->index++;
        Bindings empty;
        bindings_init(&empty);
        outcome_set_add(&frame->paths, is_true_atom(value) ? atom_unit(a)
            : atom_error(a, frame->atom, atom_expr3(a, frame->live[0],
                atom_symbol(a, "not"), atom_bool(a, true))), &empty);
        return;
    }
    if (frame->control.operation == CETTA_CONTROL_BRANCH) {
        bool truth = is_true_atom(value);
        bool falsity = is_false_atom(value);
        if (truth || falsity) {
            frame->index++;
            Atom *body = truth ? expr_arg(frame->atom, frame->control.first)
                : frame->control.last != CETTA_CONTROL_OPERAND_ABSENT ? expr_arg(frame->atom, frame->control.last)
                : legacy_empty_sentinel(a);
            if (he_not_reducible(body)) {
                Atom *if_atom = frame->place_scope != 0u
                    ? he_canonical_place_materialize(
                          g_he_canonical_driver, frame->place_scope, a, frame->atom)
                    : frame->atom;
                outcome_set_add(&frame->paths,
                    he_canonical_if_call(a, if_atom, value), &source->env);
            } else if (he_environment_vacant(&source->env)) {
                he_canonical_control_body_scoped(frame, body, &source->env,
                    single, frame->type, frame->place_scope);
            } else {
                if (frame->place_scope != 0u)
                    body = he_canonical_place_materialize(
                        g_he_canonical_driver, frame->place_scope, a, body);
                body = bindings_apply_if_vars(&source->env, a, body);
                he_canonical_control_body(frame, body, &source->env,
                    single, frame->type);
            }
        } else if (atom_is_legacy_empty_sentinel(value)) {
            frame->index++;
        } else if (atom_is_error(value)) {
            frame->index++;
            outcome_set_add_existing(&frame->paths, source);
        } else if (value->kind == ATOM_VAR) {
            BindingsBuilder refined;
            bool initialized = bindings_builder_init(&refined, &source->env);
            unsigned branch = (unsigned)frame->head_index++;
            if (frame->head_index == 2u) {
                frame->index++;
                frame->head_index = 0u;
            }
            if (initialized && bindings_builder_add_var_fresh(&refined, value,
                    atom_symbol_id(a, branch ? g_builtin_syms.false_text
                        : g_builtin_syms.true_text))) {
                Atom *body = !branch ? expr_arg(frame->atom, frame->control.first)
                    : frame->control.last != CETTA_CONTROL_OPERAND_ABSENT ? expr_arg(frame->atom, frame->control.last)
                    : legacy_empty_sentinel(a);
                if (he_not_reducible(body))
                    outcome_set_add(&frame->paths,
                        he_canonical_if_call(a, frame->atom, value),
                        bindings_builder_bindings(&refined));
                else
                    he_canonical_control_body(frame, body,
                        bindings_builder_bindings(&refined), false, frame->type);
            }
            if (initialized)
                bindings_builder_free(&refined);
        } else {
            frame->index++;
            /* A condition cast at its formal leaves any other value to
             * match no if equation: the call stays as it is. */
            bool rejected = false;
            if (!frame->condition_cast) {
                Atom **types = NULL;
                uint32_t count = eval_get_atom_types_profiled(frame->space, a,
                                                              value, &types);
                rejected = eval_if_condition_rejected(
                    frame->space, a, frame->atom, value, types, count,
                    &frame->paths, &source->env);
                free(types);
            }
            if (!rejected) {
                Atom *if_atom = frame->place_scope != 0u
                    ? he_canonical_place_materialize(
                          g_he_canonical_driver, frame->place_scope, a, frame->atom)
                    : frame->atom;
                outcome_set_add(&frame->paths,
                    he_canonical_if_call(a, if_atom, value), &source->env);
            }
        }
        return;
    }
    assert(frame->control.operation == CETTA_CONTROL_SEQUENCE);
    frame->index++;
    if (atom_is_legacy_empty_sentinel(value))
        return;
    if ((frame->selected && !held_error && atom_is_error(value)) ||
        frame->has_functions) {
        if (frame->selected && frame->has_non_functions)
            return;
        Bindings empty;
        bindings_init(&empty);
        outcome_set_add(&frame->paths, value, &empty);
        return;
    }
    Atom *raw_pattern = expr_arg(frame->atom, frame->control.first);
    Atom *pattern = frame->place_scope != 0u
        ? he_canonical_place_materialize(
              g_he_canonical_driver, frame->place_scope, a, raw_pattern)
        : raw_pattern;
    Atom *body = expr_arg(frame->atom, frame->control.last);
    bool let_use_places = g_he_canonical_driver &&
        g_he_canonical_driver->place_gc_linked &&
        he_environment_vacant(&source->env) &&
        !atom_has_vars(value) &&
        (!frame->preserve_bindings || frame->query_closed) &&
        atom_head_symbol_id(body) != g_builtin_syms.collapse_bind &&
        !(active_eval_session()->profile == cetta_profile_he_compat() &&
          (atom_is_he_evaluated(body) ||
           (body->structural_facts & ATOM_STRUCTURAL_HAS_HE_EVALUATED) != 0u));
    if (let_use_places && pattern->kind == ATOM_VAR) {
        CettaMamPlaceScope next_scope = 0u;
        if (he_canonical_place_bind_one(
                g_he_canonical_driver, frame->place_scope,
                pattern, value, &next_scope)) {
            Bindings empty;
            bindings_init(&empty);
            he_canonical_control_body_scoped(
                frame, body, &empty, single && frame->fuel != 0,
                he_canonical_undefined_range_demand(frame), next_scope);
            return;
        }
    }
    /* Keep all witnesses on the rooted frame. Only one continuation
     * runs at a time, and resuming it must not reread a changed Space. */
    if (!frame->work.len && pattern->kind != ATOM_VAR &&
        (atom_has_identity_grounded(value) || atom_has_identity_grounded(pattern))) {
        __attribute__((cleanup(binding_set_free))) BindingSet paths = {0};
        if (he_space_matches(a, value, pattern, &source->env, &paths)) {
            if (!paths.len) return;
            for (CettaCount i = 0u; i < paths.len; ++i)
                outcome_set_add_move(&frame->work, value, &paths.items[i]);
        }
    }
    bool witnessed = frame->work.len != 0u;
    const Bindings *seed = &source->env;
    if (witnessed) {
        single &= frame->work.len == 1u;
        seed = &frame->work.items[frame->path_index++].env;
        if (frame->path_index < frame->work.len)
            --frame->index;
    }
    BindingsBuilder matched;
    bool ready = bindings_builder_init(&matched, seed);
    if (witnessed && frame->path_index == frame->work.len) {
        outcome_set_clear(&frame->work);
        frame->path_index = 0u;
    }
    if (!ready) return;
    bool admitted = witnessed || (pattern->kind == ATOM_VAR
        ? bindings_builder_add_var_fresh(&matched, pattern, value)
        : match_atoms_builder(value, pattern, &matched, a));
    if (admitted) {
        const Bindings *bb = bindings_builder_bindings(&matched);
        CettaMamPlaceScope next_scope = 0u;
        if (let_use_places && !witnessed &&
            he_canonical_place_bind_from_bindings(
                g_he_canonical_driver, frame->place_scope, bb, &next_scope)) {
            Bindings empty;
            bindings_init(&empty);
            he_canonical_control_body_scoped(
                frame, body, &empty, single && frame->fuel != 0,
                he_canonical_undefined_range_demand(frame), next_scope);
            bindings_builder_free(&matched);
            return;
        }
        if (frame->place_scope != 0u)
            body = he_canonical_place_materialize(
                g_he_canonical_driver, frame->place_scope, a, body);
        Bindings visible;
        if (bindings_project_body_visible_env(a, body, bb, &visible)) {
            if (pattern->kind != ATOM_VAR &&
                atom_head_symbol_id(body) == g_builtin_syms.collapse_bind &&
                expr_nargs(body) == 1u && eval_uses_fork_he_laws()) {
                /* The operand evaluates with the bindings. The observer
                 * keeps the written variables as the roots of its capture. */
                Bindings environment;
                bindings_init(&environment);
                if (bindings_try_merge_live(&environment, &frame->env) &&
                    bindings_try_merge_live(&environment, &visible)) {
                    Atom *operand = bindings_apply_if_vars(
                        &environment, a, expr_arg(body, 0u));
                    he_canonical_control_schedule(frame->space, a, body, NULL,
                        operand, frame->fuel, &environment, frame->preserve_bindings,
                        frame->query_closed, false, &frame->paths);
                }
                bindings_free(&environment);
                bindings_free(&visible);
                bindings_builder_free(&matched);
                return;
            }
            body = bindings_apply_projected_body_visible(&visible, a, body);
            Bindings empty;
            bindings_init(&empty);
            bool retained = frame->selected
                ? !(pattern->kind == ATOM_VAR &&
                    !atom_contains_vars(expr_arg(frame->atom, frame->control.last)))
                : !single || (frame->preserve_bindings && !frame->query_closed);
            /* let's range is %Undefined%
             * (he_canonical_undefined_range_demand). */
            he_canonical_control_body(frame, body, retained ? bb : &empty,
                single && !frame->selected,
                he_canonical_undefined_range_demand(frame));
            bindings_free(&visible);
        }
    }
    bindings_builder_free(&matched);
}

#include "eval_he_pattern_control.inc"

static bool he_canonical_dispatch_schedule(Space *s, Arena *a, Atom *atom,
    Atom *type, int fuel, const Bindings *env, bool preserve, OutcomeSet *os) {
    if (!g_he_canonical_driver || !he_canonical_enabled())
        return false;
    bool closed = he_canonical_query_closed(eval_gc_enabled() &&
        !atom_contains_vars(atom));
    HeCanonicalFrame *frame = he_canonical_push(HE_CANONICAL_DISPATCH,
        s, a, atom, type, fuel, env, preserve, os);
    if (frame)
        frame->query_closed |= closed;
    return true;
}

static bool he_canonical_project_contract(HeCanonicalFrame *frame,
    Outcome *head, Outcome *path, Atom **also, CettaExprLen also_count,
    Bindings *out) {
    MatchVisibleVarSet visible;
    match_visible_var_set_init(&visible);
    collect_match_visible_vars_rec(frame->atom, &visible);
    collect_match_visible_vars_rec(frame->type, &visible);
    collect_match_visible_vars_rec(outcome_atom_materialize(frame->arena, head), &visible);
    BindingsBuilder acquired;
    bool initialized = bindings_builder_init(&acquired, &frame->env);
    bool ok = initialized && bindings_builder_merge_commit(&acquired, &head->env) &&
        bindings_builder_merge_commit(&acquired, &path->env);
    Bindings projected;
    bindings_init(&projected);
    ok = ok && project_match_visible_bindings(frame->arena, &visible,
        bindings_builder_bindings(&acquired), &projected);
    if (initialized)
        bindings_builder_free(&acquired);
    match_visible_var_set_free(&visible);
    BindingsBuilder merged;
    initialized = ok && bindings_builder_init(&merged, &frame->env);
    ok = initialized && bindings_builder_merge_commit(&merged, &projected);
    bindings_free(&projected);
    if (ok)
        bindings_builder_take(&merged, out);
    if (initialized)
        bindings_builder_free(&merged);
    return ok;
}

static void he_canonical_tail_push(HeCanonicalFrame *frame,
    Atom *invocation, Atom *body, Atom *type, const Bindings *env, OutcomeSet *target) {
    body = resolve_registry_refs(frame->arena, body);
    if (he_not_reducible(body)) {
        outcome_set_add(target, body, env);
    } else if (atom_head_symbol_id(body) == g_builtin_syms.function) {
        he_canonical_instruction_push(frame, invocation, body, type,
            env, false, false, target);
    } else if (frame->fuel == 0) {
        eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_FUEL);
    } else {
        HeCanonicalFrame *tail = he_canonical_push(HE_CANONICAL_CALL, frame->space, frame->arena,
            body, type ? type : frame->type,
            frame->fuel > 0 ? frame->fuel - 1 : frame->fuel,
            env, frame->preserve_bindings, target);
        if (tail) {
            /* Callee equation bodies enter a fresh lexical scope and must
             * never read caller let/case places. */
            tail->place_scope = 0u;
            tail->query_closed |= frame->query_closed;
            /* The body of the last argument tuple's only equation, or of a
             * delivery: what remains is to publish the invocation. */
            frame->tail_waiting = frame->kind == HE_CANONICAL_DISPATCH &&
                (frame->phase == 7u ||
                 (frame->phase == 5u && frame->index >= frame->child.len));
        }
    }
}

/* An equation's body runs under what it, its call and their types can read.
 * The caller's other bindings stay on the call's frame, whose publication
 * adds them to each answer, and nothing reads the arguments' own any more:
 * carried along, they would gather over every finished step of a recursion. */
static bool he_canonical_body_environment(const HeCanonicalFrame *frame,
    Atom *body, Atom *type, Bindings *env) {
    if (!frame->preserve_bindings || !bindings_has_any_entries(env))
        return true;
    Atom *roots[5];
    size_t count = he_canonical_call_roots(frame, roots);
    roots[count++] = body;
    if (type)
        roots[count++] = type;
    Bindings reached;
    if (!bindings_project_reachable(env, roots, count, &reached)) {
        eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
        return false;
    }
    bindings_replace(env, &reached);
    return true;
}

static void he_canonical_dispatch_call(HeCanonicalFrame *frame, Outcome *call) {
    Arena *a = frame->arena;
    OutcomeSet *sink = he_relay_sink(frame, &frame->paths);
    Atom *source = outcome_atom_materialize(a, call);
    Bindings *env = &call->env;
    /* A call whose parts all evaluated to themselves is its source: publish
     * that atom, so a value keeps the sharing it was built with. */
    if (source && source != frame->atom && source == call->atom &&
        call->kind == CETTA_OUTCOME_INLINE &&
        !variant_instance_present(&call->variant) &&
        he_value_same_parts(source, frame->atom)) {
        call->atom = frame->atom;
        call->materialized_atom = frame->atom;
        source = frame->atom;
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HE_COMPLETED_VALUE_SHARED);
    }
    if (atom_is_legacy_empty_or_error(source)) {
        outcome_set_add_existing(sink, call);
        return;
    }
    if (!frame->selected)
        source = he_tuple_callback(a, frame->atom, source);
    source = resolve_registry_refs(a, source);
    Atom *return_type = frame->selected ? frame->live[1] : frame->type;
    if (return_type)
        return_type = bindings_apply_if_vars(env, a, return_type);
    if (frame->selected && he_typed_state_operation(frame->space, a, source,
            frame->fuel, env, frame->preserve_bindings, sink))
        return;
    if (frame->selected && (he_minimal_instruction(source) ||
        atom_head_symbol_id(source) == g_builtin_syms.superpose) &&
        atom_head_symbol_id(source) != g_builtin_syms.call_native) {
        he_canonical_instruction_push(frame, source, source, return_type, env,
            true, frame->typed, sink);
        return;
    }
    if (source->kind == ATOM_EXPR && source->expr.len) {
        Atom *head = source->expr.elems[0];
        CettaExprLen nargs = source->expr.len - 1u;
        if (he_retained_execution_active() && cetta_foreign_provider_callable_at(frame->space, head)) {
            he_canonical_push(HE_CANONICAL_PROVIDER, frame->space, a, source,
                return_type, frame->fuel, env, frame->preserve_bindings, sink);
            return;
        }
        Atom *tail = NULL, *tail_type = NULL;
        Bindings tail_env;
        bindings_init(&tail_env);
        bool foreign = dispatch_foreign_outcomes(frame->space, a, head,
            source->expr.elems + 1u, (uint32_t)nargs, return_type, frame->fuel,
            env, true, frame->preserve_bindings, &tail, &tail_type,
            &tail_env, sink);
        if (foreign) {
            if (tail)
                he_canonical_push(HE_CANONICAL_CALLER, frame->space, a,
                    tail, tail_type, frame->fuel, &tail_env,
                    frame->preserve_bindings, sink);
            bindings_free(&tail_env);
            return;
        }
        bindings_free(&tail_env);
        if (is_capture_closure(head)) {
            if (g_hyperpose_thread_unsafe_requested &&
                eval_mark_hyperpose_thread_unsafe()) {
                outcome_set_add(sink,
                    legacy_empty_sentinel(a), env);
            } else if (nargs != 1u) {
                outcome_set_add(sink, atom_error(a, source,
                    atom_symbol(a, "IncorrectNumberOfArguments")), env);
            } else {
                CaptureClosure *closure = head->ground.ptr;
                Space *context = closure ? eval_capture_context_space(
                    a, closure->space_ptr, true) : NULL;
                if (context)
                    he_canonical_push(HE_CANONICAL_CAPTURE,
                        context, a, source, NULL, frame->fuel,
                        env, frame->preserve_bindings, sink);
                else
                    eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
            }
            return;
        }
        if (is_petta_runtime_callable(head)) {
            (void)dispatch_petta_callable_outcomes(frame->space, a, head,
                source->expr.elems + 1u, (uint32_t)nargs, frame->fuel,
                env, frame->preserve_bindings, sink);
            return;
        }
        if (head->kind == ATOM_SYMBOL && is_grounded_op(head->sym_id)) {
            CettaCallOutcome produced;
            bool handled = dispatch_native_invocation(frame->space, a,
                &(CettaInvocation){.head = binding_value_from_atom(head),
                    .supplied = {.atoms = source->expr.elems + 1u, .count = nargs}},
                frame->typed, &produced);
            Atom *value = NULL;
            if (handled && sequence_native_call(
                    frame->space, a, produced, eval_grounded_result_is_final(),
                    return_type, env, sink, &value))
                return;
            if (value) {
                if (frame->typed)
                    he_canonical_tail_push(frame, source, value, return_type,
                        env, sink);
                else
                    he_canonical_push(HE_CANONICAL_CALLER, frame->space, a,
                        value, return_type, frame->fuel, env,
                        frame->preserve_bindings, sink);
                return;
            }
        }
    }
    /* Matching completes before bodies run. Every pending occurrence owns
     * its fresh bindings; later calls acquire the source's current revision. */
    OutcomeSet pending;
    outcome_set_init(&pending);
    HeRawQuery query = { .arena = a, .prefix = env, .outcomes = &pending };
    CettaCount matched = eval_query_equations_visit(frame->space, source, a,
        he_raw_query_result, &query);
    if (!matched) {
        /* Its own value, answered with the bindings it was asked under: no
         * argument check or argument added one. */
        if (frame->selected && frame->typed &&
            (source == frame->atom ||
             he_value_same_value(source, frame->atom)) &&
            bindings_eq(&call->env, &frame->env)) {
            he_value_certify(frame->space, a, frame->fuel, frame->atom);
            /* A certified source is its own value with its parts: answering
             * it keeps the sharing it was built with, where the rebuilt
             * call holds a fresh copy of each part. */
            if (source != frame->atom && call->kind == CETTA_OUTCOME_INLINE &&
                !variant_instance_present(&call->variant) &&
                he_value_find(frame->atom)) {
                call->atom = frame->atom;
                call->materialized_atom = frame->atom;
            }
        }
        he_stuck_call_outcome(a, call);
        if (call->kind == CETTA_OUTCOME_INLINE && call->atom &&
            !variant_instance_present(&call->variant)) {
            Atom *value = he_compat_stuck_value(a, call->atom, frame->atom);
            if (call->materialized_atom == call->atom)
                call->materialized_atom = value;
            call->atom = value;
        }
        if (frame->selected || !he_cast_completed_tuple(
                frame->space, a, return_type, call, sink))
            outcome_set_add_existing(sink, call);
        outcome_set_free(&pending);
        return;
    }
    /* An equation whose body is NotReducible leaves this call unreduced:
     * that alternative's value is the call, as when no equation applies,
     * and the marker never runs as a body. */
    CettaCount reducing = 0u;
    for (CettaCount i = 0u; i < pending.len; i++) {
        if (he_not_reducible(outcome_preview_atom(&pending.items[i]))) {
            Atom *value = he_compat_stuck_value(a,
                he_stuck_call_value(a, source), frame->atom);
            const Bindings *bindings = &pending.items[i].env;
            if (frame->selected || !he_cast_tuple_value(
                    frame->space, a, return_type, value, bindings, sink))
                outcome_set_add(sink, value, bindings);
        } else {
            reducing++;
        }
    }
    if (!reducing) {
        outcome_set_free(&pending);
        return;
    }
    if (frame->typed && pending.len == 1u) {
        SearchContext context;
        if (search_context_init(&context, env, NULL)) {
            Atom *body = NULL, *type = NULL;
            Bindings continuation;
            bindings_init(&continuation);
            Outcome *seed = &pending.items[0];
            if (query_delayed_result_apply_single_tail(NULL, &context,
                    env, a, return_type, frame->preserve_bindings,
                    seed->atom, &seed->env, &seed->variant,
                    &body, &type, &continuation) &&
                he_canonical_body_environment(frame, body, type,
                    &continuation))
                he_canonical_tail_push(frame, source, body, type,
                    &continuation, sink);
            bindings_free(&continuation);
            search_context_free(&context);
        }
        outcome_set_free(&pending);
        return;
    }
    /* Save this complete producer frontier in a child return sequencer. */
    HeCanonicalFrame *result = he_canonical_push(HE_CANONICAL_RESULT,
        frame->space, a, source, return_type, frame->fuel, NULL,
        frame->preserve_bindings, sink);
    if (result) {
        result->answers_as_expression = frame->answers_as_expression;
        for (CettaCount i = 0u; i < pending.len; i++) {
            Outcome *seed = &pending.items[i];
            Atom *body = outcome_preview_atom(seed);
            if (!he_not_reducible(body) &&
                (variant_instance_present(&seed->variant) ||
                 he_canonical_body_environment(frame, body, return_type,
                     &seed->env)))
                outcome_set_add_existing_move(&result->work, seed);
        }
        result->phase = 2u;
    }
    outcome_set_free(&pending);
}

static void he_canonical_resume_dispatch(HeCanonicalFrame *frame) {
    Arena *a = frame->arena;
    if (frame->phase == 0u) {
        SymbolId head = atom_head_symbol_id(frame->atom);
        if (eval_current_pattern_control_arity(head)) {
            frame->kind = HE_CANONICAL_PATTERN;
            return;
        }
        Atom *op = frame->atom->expr.elems[0];
        uint32_t nargs = 0u;
        if (!expr_nargs_u32(frame->atom, &nargs)) {
            outcome_set_add(frame->target,
                expr_arity_too_large_error(a, frame->atom), &frame->env);
            he_canonical_pop();
            return;
        }
        Atom **unfinished = NULL;
        uint32_t unfinished_count = 0u;
        frame->dtt_since = space_he_dtt_unknowns_made();
        frame->type_count = eval_he_call_head_types(frame->space, a, op, &frame->types,
                                                    &unfinished, &unfinished_count);
        /* HE-fixed answers a call whose head's type search the bound left
         * unfinished by the errors that stopped it. */
        if (unfinished_count) {
            for (uint32_t i = 0u; i < unfinished_count; i++)
                outcome_set_add(frame->target,
                    unfinished[i], &frame->env);
            he_canonical_pop();
            return;
        }
        if (frame->types)
            eval_gc_root_frame_enter_outcome_continuation(&frame->type_root,
                frame->types, frame->type_count, NULL, NULL);
        ApplicabilityErrors all_errors;
        applicability_errors_init(&all_errors);
        /* With several function types the first that applies is looked for
         * before anything is said of those that do not. */
        bool saying = frame->type_count < 2u || eval_he_dtt_active();
        for (uint32_t i = 0u;; i++) {
            if (i == frame->type_count) {
                if (saying || !frame->has_functions)
                    break;
                saying = true;
                i = 0u;
            }
            if (!is_function_type(frame->types[i])) {
                frame->has_non_functions = true;
                continue;
            }
            if (builtin_other_arity(head, nargs, frame->types[i]))
                continue;
            frame->has_functions = true;
            Atom *fresh = cetta_instantiate_frame_syntax(a, frame->types[i]);
            ApplicabilityErrors errors;
            applicability_errors_init(&errors);
            ApplicabilityTypes contracts;
            applicability_types_init(&contracts);
            g_he_dtt_call_since = frame->dtt_since;
            g_he_dtt_call_since_set = eval_he_dtt_active();
            bool ok = check_function_applicable(frame->atom, fresh,
                frame->type ? frame->type : atom_undefined_type(a),
                frame->space, a, frame->fuel, frame->type_count > 1u,
                saying ? &errors : NULL, &contracts, &frame->work);
            g_he_dtt_call_since_set = false;
            applicability_types_free(&contracts);
            if (ok) {
                frame->selected = true;
                /* The head is evaluated at its function type with the
                 * unknowns the check made open, as its result is. */
                if (g_he_dtt_opened_signature &&
                    frame->work.len == 1u)
                    fresh = g_he_dtt_opened_signature;
                g_he_dtt_opened_signature = NULL;
                frame->live[0] = fresh;
                applicability_errors_free(&errors);
                break;
            }
            for (uint32_t j = 0u; j < errors.len; j++)
                applicability_errors_push(&all_errors, errors.items[j]);
            applicability_errors_free(&errors);
        }
        if (!frame->selected && frame->has_functions) {
            he_dtt_keep_unfinished_errors(&all_errors);
            /* A tuple interpretation competes with the refused applications.
             * Keep the diagnostics until a successful answer exists. */
            for (uint32_t i = 0u; i < all_errors.len; i++) {
                Atom *err = frame->place_scope != 0u
                    ? he_canonical_place_materialize(
                          g_he_canonical_driver, frame->place_scope, a,
                          all_errors.items[i])
                    : all_errors.items[i];
                outcome_set_add(frame->target, err, &frame->env);
            }
            if (!frame->has_non_functions) {
                applicability_errors_free(&all_errors);
                he_canonical_pop();
                return;
            }
        }
        applicability_errors_free(&all_errors);
        if (frame->selected) {
            frame->phase = 1u;
        } else {
            frame->phase = 5u;
            he_canonical_arguments_push(frame, NULL, frame->atom->expr.elems,
                NULL, frame->atom->expr.len, &frame->env, &frame->child, false);
            return;
        }
    }
    if (frame->phase == 1u) {
        if (frame->path_index >= frame->work.len) {
            he_canonical_pop();
            return;
        }
        Atom *codomain = outcome_atom_materialize(a,
            &frame->work.items[frame->path_index]);
        frame->live[1] = he_result_observation(a, frame->live[0], codomain,
            frame->type, &frame->answers_as_expression);
        frame->head_index = 0u;
        outcome_set_free(&frame->child);
        outcome_set_init(&frame->child);
        frame->phase = 2u;
        he_canonical_argument_schedule(frame->space, a,
            he_head_demand(a, frame->live[0], &frame->work.items[frame->path_index],
                           frame->type_count),
            frame->atom->expr.elems[0], frame->fuel, &frame->env, &frame->child);
        return;
    }
    if (frame->phase == 2u) {
        if (frame->head_index >= frame->child.len) {
            frame->path_index++;
            frame->phase = 1u;
            return;
        }
        Outcome *head = &frame->child.items[frame->head_index];
        Atom *op = outcome_atom_materialize(a, head);
        if (atom_is_legacy_empty_or_error(op) && !atom_eq(op, frame->atom->expr.elems[0])) {
            /* A closed publication keeps only what the error reaches. */
            if (frame->publish_closed)
                he_canonical_publish_range(frame, &frame->child,
                    frame->head_index, frame->head_index + 1u, true);
            else
                outcome_set_add_prefixed_outcome(a, frame->target, head,
                    &frame->env, frame->preserve_bindings);
            frame->head_index++;
            return;
        }
        CettaExprLen nargs = frame->atom->expr.len - 1u;
        Atom **domains = nargs ? cetta_malloc(sizeof(Atom *) * (size_t)nargs) : NULL;
        if (nargs && !domains) {
            eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY); return;
        }
        for (CettaExprIndex i = 0u; i < nargs; i++) {
            domains[i] = function_argument_domain(
                &frame->work.items[frame->path_index].env, a, frame->live[0], i);
            if (!domains[i]) {
                free(domains);
                eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY); return;
            }
        }
        /* he-dtt: how the check named each dependent binder decides what
         * each argument's value must do (he_dtt_argument_plan); the values
         * it names stay in the bindings the arguments are evaluated with. */
        bool planned = eval_he_dtt_active() && !frame->live[3];
        if (planned)
            he_dtt_argument_plan(a, frame->atom, frame->live[0],
                &frame->work.items[frame->path_index].env, domains, nargs);
        Bindings applicable;
        bindings_init(&applicable);
        if (!he_canonical_project_contract(frame, head,
                &frame->work.items[frame->path_index],
                planned ? domains : NULL, planned ? nargs : 0u, &applicable)) {
            free(domains);
            bindings_free(&applicable);
            frame->head_index++;
            return;
        }
        outcome_set_free(&frame->paths);
        outcome_set_init(&frame->paths);
        frame->index = 0u;
        frame->phase = 3u;
        he_canonical_arguments_push(frame, op, frame->atom->expr.elems + 1u,
            domains, nargs, &applicable, &frame->paths, true);
        free(domains);
        bindings_free(&applicable);
        return;
    }
    if (frame->phase == 3u) {
        if (frame->index >= frame->paths.len) {
            /* Completed results are in the target, not an applicability
             * accumulator: a later empty branch cannot erase earlier ones. */
            frame->head_index++;
            frame->phase = 2u;
            return;
        }
        Outcome *call = &frame->paths.items[frame->index++];
        /* The call frontier and return frontier must be different owners. */
        HeCanonicalFrame *delivery = he_canonical_push(HE_CANONICAL_DISPATCH,
            frame->space, a, frame->atom, frame->live[1], frame->fuel,
            &frame->env, frame->preserve_bindings, frame->target);
        if (delivery) {
            delivery->selected = true;
            delivery->query_closed |= frame->query_closed;
            delivery->typed = frame->type_count == 1u &&
                frame->work.len == 1u && frame->child.len == 1u &&
                frame->paths.len == 1u;
            delivery->live[1] = frame->live[1];
            delivery->live[2] = frame->type;
            delivery->answers_as_expression = frame->answers_as_expression;
            delivery->publish_closed = frame->publish_closed;
            outcome_set_add_existing(&delivery->child, call);
            delivery->phase = 6u;
            if (delivery->typed) {
                /* All applicability, head and argument alternatives are
                 * consumed. Only the delivery publishes this invocation. */
                frame->phase = 8u;
                outcome_set_free(&frame->work);
                outcome_set_free(&frame->child);
                outcome_set_free(&frame->paths);
                if (frame->types) {
                    eval_gc_root_frame_leave(&frame->type_root);
                    free(frame->types);
                    frame->types = NULL;
                    frame->type_count = 0u;
                }
                he_canonical_retire_input_roots(frame);
            }
        }
        return;
    }
    if (frame->phase == 5u) {
        if (frame->index >= frame->child.len) {
            he_relay_finish(frame, &frame->paths, true, false);
            he_canonical_pop();
            return;
        }
        frame->typed = frame->child.len == 1u;
        CettaCount consumed = frame->index++;
        he_canonical_dispatch_call(frame, &frame->child.items[consumed]);
        outcome_free_fields(&frame->child.items[consumed]);
        return;
    }
    if (frame->phase == 6u) {
        frame->phase = 7u;
        he_canonical_dispatch_call(frame, &frame->child.items[0]);
        outcome_free_fields(&frame->child.items[0]);
        return;
    }
    if (frame->phase == 7u) {
        if (frame->answers_as_expression && !he_retained_execution_active())
            he_require_expression_answers(frame->space, a, NULL, &frame->paths, 0u);
        he_relay_finish(frame, &frame->paths, true, false);
        he_canonical_pop();
    } else if (frame->phase == 8u) {
        he_canonical_pop();
    }
}

static bool he_canonical_match_schedule(Space *s, Arena *a, Atom *atom,
    Atom *type, int fuel, const Bindings *env, bool preserve,
    OutcomeSet *os) {
    if (!g_he_canonical_driver || !he_canonical_enabled() ||
        atom_head_symbol_id(atom) != g_builtin_syms.match)
        return false;
    CettaExprLen nargs = expr_nargs(atom);
    if (nargs == 2u) {
        Atom *conjunction = resolve_registry_refs(a, expr_arg(atom, 0));
        if (conjunction->kind != ATOM_EXPR || conjunction->expr.len < 2u ||
            !atom_is_symbol_id(conjunction->expr.elems[0], g_builtin_syms.comma))
            return false;
    } else if (nargs == 3u) {
        CettaMorkSpaceHandle *bridge = NULL;
        Atom *space_ref = resolve_registry_refs(a, expr_arg(atom, 0));
        if (g_library_context && cetta_library_lookup_explicit_mork_bridge(
                g_library_context, space_ref, &bridge) && bridge)
            return false;
    } else
        return false;
    bool closed = he_canonical_query_closed(eval_gc_enabled() &&
        !atom_contains_vars(atom));
    HeCanonicalFrame *frame = he_canonical_push(HE_CANONICAL_MATCH,
        s, a, atom, type, fuel, env, preserve, os);
    if (frame) {
        frame->sourced_match = nargs == 2u;
        frame->query_closed |= closed;
    }
    return true;
}

static void he_canonical_match_error(HeCanonicalFrame *frame, const char *reason) {
    outcome_set_add(frame->target, space_arg_error(frame->arena,
        frame->atom, reason), &frame->env);
    he_canonical_pop();
}

static void he_canonical_match_initialize(HeCanonicalFrame *frame) {
    Arena *a = frame->arena;
    Atom *conjunction = frame->sourced_match
        ? resolve_registry_refs(a, expr_arg(frame->atom, 0)) : NULL;
    CettaExprLen capacity = frame->sourced_match
        ? conjunction->expr.len - 1u : 16u;
    HeCanonicalRegisters *registers = cetta_malloc(sizeof(*registers));
    if (!registers) { eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY); return; }
    memset(registers, 0, sizeof(*registers));
    registers->len = frame->sourced_match ? capacity : 1u;
    registers->source = cetta_malloc(sizeof(Atom *) * (size_t)capacity);
    registers->types = cetta_malloc(sizeof(Atom *) * (size_t)capacity);
    registers->prefix = cetta_malloc(sizeof(Atom *) * (size_t)capacity);
    frame->match_spaces = cetta_malloc(sizeof(Space *) * (size_t)capacity);
    if (!registers->source || !registers->types || !registers->prefix || !frame->match_spaces) {
        free(registers->source); free(registers->types); free(registers->prefix); free(registers);
        free(frame->match_spaces); frame->match_spaces = NULL;
        eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY); return;
    }
    memset(registers->source, 0, sizeof(Atom *) * (size_t)capacity);
    memset(registers->types, 0, sizeof(Atom *) * (size_t)capacity);
    memset(registers->prefix, 0, sizeof(Atom *) * (size_t)capacity);
    memset(frame->match_spaces, 0, sizeof(Space *) * (size_t)capacity);
    frame->registers = registers;
    frame->owns_registers = true;
    eval_gc_root_frame_enter_function_args_machine(&registers->root,
        &registers->op, registers->source, (size_t)capacity,
        registers->types, (size_t)capacity, registers->prefix,
        (size_t)capacity, &frame->work);
    if (frame->sourced_match) {
        for (CettaExprIndex i = 0u; i < capacity; i++) {
            Atom *leg = conjunction->expr.elems[i + 1u];
            if (leg->kind != ATOM_EXPR || leg->expr.len != 2u) {
                he_canonical_match_error(frame,
                    "each sourced conjunct must be (space pattern)");
                return;
            }
            registers->source[i] = resolve_registry_refs(a, leg->expr.elems[1]);
            registers->types[i] = leg->expr.elems[0];
        }
        frame->live[0] = resolve_registry_refs(a, expr_arg(frame->atom, 1));
    } else {
        registers->source[0] = resolve_registry_refs(a, expr_arg(frame->atom, 1));
        registers->types[0] = expr_arg(frame->atom, 0);
        frame->live[0] = resolve_registry_refs(a, expr_arg(frame->atom, 2));
    }
    frame->phase = 1u;
}

typedef struct {
    Arena *arena;
    OutcomeSet *solutions;
} HeCanonicalJoinedSolutions;

static bool he_canonical_joined_solution(const Bindings *solution, void *raw) {
    HeCanonicalJoinedSolutions *joined = raw;
    outcome_set_add(joined->solutions, atom_unit(joined->arena), solution);
    return true;
}

/* Whether the first `legs` legs of a fused chain read one PathMap space. */
static bool he_canonical_legs_share_pathmap(const HeCanonicalFrame *frame,
                                            CettaExprLen legs) {
    Space *space = frame->match_spaces[0];
    if (!space || !space_engine_uses_pathmap(space->match_backend.kind))
        return false;
    for (CettaExprIndex leg = 1u; leg < legs; leg++) {
        if (frame->match_spaces[leg] != space)
            return false;
    }
    return true;
}

static void he_canonical_match_plan(HeCanonicalFrame *frame) {
    HeCanonicalRegisters *registers = frame->registers;
    Arena *a = frame->arena;
    if (!frame->sourced_match) {
        Atom *error = guard_mork_space_syntax(a, frame->atom,
            frame->match_spaces[0], "match", "mork:match");
        if (error) {
            outcome_set_add(frame->target, error, &frame->env);
            he_canonical_pop();
            return;
        }
    }
    if (!frame->sourced_match && !match_pattern_is_connective(registers->source[0])) {
        MatchStep steps[16];
        /* bodies[i]: the body under legs 0..i. */
        Atom *bodies[16];
        uint32_t count = 1u;
        steps[0] = (MatchStep){frame->match_spaces[0], registers->source[0]};
        Atom *body = frame->live[0];
        bodies[0] = body;
        while (count < 16u && body->kind == ATOM_EXPR && body->expr.len == 4u &&
                atom_is_symbol_id(body->expr.elems[0], g_builtin_syms.match)) {
            Atom *pattern = resolve_registry_refs(a, body->expr.elems[2]);
            if (!match_query_can_flatten(pattern))
                break;
            Space *space = g_registry ? resolve_registry_space_payload(g_registry,
                resolve_registry_refs(a, body->expr.elems[1])) : NULL;
            /* A space named by a variable of an earlier leg, or computed, is
             * known only once that leg has matched: the inner match runs on
             * its own then. */
            if (!space && g_registry)
                break;
            steps[count] = (MatchStep){space ? space : frame->space, pattern};
            body = body->expr.elems[3];
            bodies[count++] = body;
        }
        /* Reading a later leg before an earlier solution's body runs, or the
         * legs in another order than written, is the source schedule only
         * where no body touches anything.  A chain of more than two legs is
         * planned on a certificate where its template may be pure; any other
         * fuses two legs, and each later leg is a match of its own, read
         * when its branch is reached.  Two fused legs are the source
         * schedule: the second is read for each solution of the first when that
         * solution is reached. */
        frame->match_certifying = false;
        if (count > 2u) {
            if (!frame->match_uncertified &&
                match_template_may_be_pure(frame->space, body)) {
                frame->match_certifying = true;
            } else {
                count = 2u;
                body = bodies[1];
            }
        }
        match_chain_order_steps(steps, &count);
        registers->len = count;
        frame->live[0] = body;
        for (uint32_t i = 0u; i < count; i++) {
            registers->source[i] = steps[i].pattern;
            frame->match_spaces[i] = steps[i].space;
            registers->prefix[i] = atom_space(a, steps[i].space);
        }
    }
    /* One written match has one entry view, even when it contains
     * several conjuncts. A chain of separately written matches below
     * can acquire its last view later, after earlier bodies have run. */
    if (!frame->sourced_match && registers->len == 1u) {
        Atom *pattern = registers->source[0];
        MatchScanState *state = cetta_malloc(sizeof(*state));
        bool ready = false;
        if (state) {
            state->join = NULL;
            if (!match_pattern_is_connective(pattern)) {
                ready = match_scan_open(frame->match_spaces[0], a, pattern, NULL,
                                         &state->scan, &state->reader);
            } else if (atom_head_symbol_id(pattern) == g_builtin_syms.comma &&
                       pattern->expr.len > 2u) {
                CettaExprIndex i = 1u;
                while (i < pattern->expr.len && !match_pattern_is_connective(pattern->expr.elems[i]))
                    ++i;
                if (i == pattern->expr.len)
                    state->join = space_match_join_open(frame->match_spaces[0],
                        pattern->expr.elems + 1u, pattern->expr.len - 1u, false);
                ready = state->join != NULL;
            }
        }
        if (ready) {
            frame->match_scan = state;
            frame->phase = 3u;
            frame->index = 0u;
            return;
        }
        free(state);
    }
    Bindings empty;
    bindings_init(&empty);
    outcome_set_add(&frame->work, atom_unit(a), &empty);
    CettaExprLen count = registers->len;
    /* A fused chain completes its prefix first. Its final read window is
     * acquired separately for each prefix, exactly where the source adapter
     * acquires it; a completed window is never silently reopened. */
    CettaExprLen prefix = !frame->sourced_match && count > 1u ? count - 1u : count;
    /* No body runs before the prefix completes, so where its legs read one
     * PathMap space their conjunction gives the same solutions through the
     * space's index. */
    CettaExprIndex first_leg = 0u;
    if (!frame->sourced_match && prefix > 1u &&
        he_canonical_legs_share_pathmap(frame, prefix)) {
        OutcomeSet joined;
        outcome_set_init(&joined);
        HeCanonicalJoinedSolutions sink = {.arena = a, .solutions = &joined};
        SpaceMatchPullVisitResult visited =
            space_match_backend_try_visit_conjunction_indexed(
                frame->match_spaces[0], a, registers->source, prefix, NULL,
                he_canonical_joined_solution, &sink);
        if (visited == SPACE_MATCH_PULL_VISIT_TERMINATED) {
            outcome_set_free(&joined);
            eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
            return;
        }
        if (visited == SPACE_MATCH_PULL_VISIT_COMPLETE) {
            outcome_set_free(&frame->work);
            outcome_set_init(&frame->work);
            for (CettaCount i = 0u; i < joined.len; i++)
                outcome_set_add_existing_move(&frame->work, &joined.items[i]);
            first_leg = prefix;
        }
        outcome_set_free(&joined);
    }
    for (CettaExprIndex leg = first_leg; leg < prefix; leg++) {
        OutcomeSet next;
        outcome_set_init(&next);
        for (CettaCount i = 0u; i < frame->work.len; i++) {
            BindingSet solutions;
            if (!match_query_bindings(frame->match_spaces[leg], a,
                    registers->source[leg], &frame->work.items[i].env, &solutions)) {
                eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
                outcome_set_free(&next);
                return;
            }
            for (CettaIndex j = 0u; j < solutions.len; j++)
                outcome_set_add(&next, atom_unit(a), &solutions.items[j]);
            binding_set_free(&solutions);
        }
        outcome_set_free(&frame->work);
        outcome_set_init(&frame->work);
        for (CettaCount i = 0u; i < next.len; i++)
            outcome_set_add_existing_move(&frame->work, &next.items[i]);
        outcome_set_free(&next);
    }
    frame->phase = 3u;
    frame->index = 0u;
}

/* Resolve an authored space producer through the same continuation driver.
 * Algebra operands are sequenced without nesting the native resolver in C. */
static void he_canonical_resume_space(HeCanonicalFrame *frame) {
    if (__builtin_expect(g_he_hoist_active_count != 0u, 0))
        g_he_hoist_impure_clock++;
    Arena *a = frame->arena;
    if (!g_registry) {
        he_canonical_pop();
        return;
    }
    if (!frame->phase) {
        if (petta_space_expression_is_algebra(frame->atom)) {
            frame->phase = 2u;
            frame->index = 1u;
            he_canonical_push(HE_CANONICAL_SPACE, frame->space, a,
                frame->atom->expr.elems[frame->index++], NULL,
                frame->fuel, NULL, false, &frame->child);
            return;
        }
        Atom *direct = resolve_registry_refs(a, frame->atom);
        Space *space = resolve_registry_space_payload(g_registry, direct);
        if (space) {
            outcome_set_add(frame->target, atom_space(a, space), &frame->env);
            he_canonical_pop();
            return;
        }
        frame->phase = 1u;
        he_canonical_push(HE_CANONICAL_EVALUATE, frame->space, a,
            frame->atom, NULL, frame->fuel, NULL, false, &frame->child);
        return;
    }
    Space *space = NULL;
    for (CettaCount i = 0u; !space && i < frame->child.len; i++)
        space = resolve_registry_space_payload(g_registry,
            outcome_atom_materialize(a, &frame->child.items[i]));
    if (!space) {
        he_canonical_pop();
        return;
    }
    if (frame->phase == 2u) {
        if (frame->live[0]) {
            Space *previous = resolve_registry_space_payload(g_registry, frame->live[0]);
            bool is_meet = atom_is_symbol_id(
                frame->atom->expr.elems[0], g_builtin_syms.comma);
            Space *folded = is_meet ? space_algebra_fresh_result(a)
                : space_algebra_union_result(a, previous, space);
            if (!folded) {
                eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
                return;
            }
            if (is_meet)
                space_algebra_add_meet(folded, previous, space);
            space = folded;
        }
        frame->live[0] = atom_space(a, space);
        outcome_set_free(&frame->child);
        outcome_set_init(&frame->child);
        if (frame->index < frame->atom->expr.len) {
            he_canonical_push(HE_CANONICAL_SPACE, frame->space, a,
                frame->atom->expr.elems[frame->index++], NULL,
                frame->fuel, NULL, false, &frame->child);
            return;
        }
    }
    outcome_set_add(frame->target, atom_space(a, space), &frame->env);
    he_canonical_pop();
}

/* A solution of a certified chain whose body is not shown pure.  Every body run
 * so far only answered, so the answers are dropped, and the chain is planned
 * again from its first leg on the source schedule. */
static void he_canonical_match_replan(HeCanonicalFrame *frame) {
    he_canonical_match_scan_close(frame);
    if (frame->relay_redirected)
        he_delivery_truncate(frame->delivery, frame->range_start);
    else {
        outcome_set_free(&frame->paths);
        outcome_set_init(&frame->paths);
    }
    outcome_set_free(&frame->work);
    outcome_set_init(&frame->work);
    outcome_set_free(&frame->child);
    outcome_set_init(&frame->child);
    frame->registers->len = 1u;
    frame->live[0] = resolve_registry_refs(frame->arena,
                                           expr_arg(frame->atom, 2));
    frame->match_uncertified = true;
    he_canonical_match_plan(frame);
}

static void he_canonical_resume_match(HeCanonicalFrame *frame) {
    if (__builtin_expect(g_he_hoist_active_count != 0u, 0))
        g_he_hoist_impure_clock++;
    Arena *a = frame->arena;
    if (!frame->phase) {
        he_canonical_match_initialize(frame);
        return;
    }
    HeCanonicalRegisters *registers = frame->registers;
    if (frame->phase == 1u) {
        if (frame->index == registers->len) {
            he_canonical_match_plan(frame);
            return;
        }
        Atom *ref = resolve_registry_refs(a, registers->types[frame->index]);
        Space *space = g_registry ? resolve_registry_space_payload(g_registry, ref) : NULL;
        if (!g_registry && !frame->sourced_match)
            space = frame->space;
        if (!space) {
            frame->phase = 2u;
            he_canonical_push(HE_CANONICAL_SPACE, frame->space, a,
                ref, NULL, frame->fuel, NULL, false, &frame->child);
            return;
        }
        frame->match_spaces[frame->index] = space;
        registers->prefix[frame->index++] = atom_space(a, space);
        return;
    }
    if (frame->phase == 2u) {
        Space *space = NULL;
        for (CettaCount i = 0u; g_registry && !space && i < frame->child.len; i++)
            space = resolve_registry_space_payload(g_registry,
                outcome_atom_materialize(a, &frame->child.items[i]));
        if (!space) {
            he_canonical_match_error(frame, frame->sourced_match
                ? "sourced conjunct space did not resolve"
                : "match expects a space as the first argument");
            return;
        }
        frame->match_spaces[frame->index] = space;
        registers->prefix[frame->index++] = atom_space(a, space);
        outcome_set_free(&frame->child);
        outcome_set_init(&frame->child);
        frame->phase = 1u;
        return;
    }
    if (frame->phase == 3u && frame->match_scan) {
        /* The pattern is the frame's register, which a collection keeps
         * current. */
        MatchScanState *state = frame->match_scan;
        state->reader.pattern = registers->source[0];
        state->reader.arena = a;
        Bindings solution;
        SpaceMatchScanStep step = state->join
            ? space_match_join_next(state->join, NULL, &solution)
            : match_scan_next(&state->scan, &state->reader, &solution);
        if (step != SPACE_MATCH_SCAN_OCCURRENCE) {
            he_canonical_match_scan_close(frame);
            if (step == SPACE_MATCH_SCAN_END) {
                he_relay_finish(frame, &frame->paths, false, false);
                he_canonical_pop();
            } else {
                /* The read could not go on: the match cannot be
                 * completed. */
                eval_mark_interrupted(match_scan_incompletion(step));
            }
            return;
        }
        outcome_set_add(&frame->child, atom_unit(a), &solution);
        bindings_free(&solution);
        frame->head_index = 0u;
        frame->phase = 4u;
    } else if (frame->phase == 3u) {
        if (frame->index == frame->work.len) {
            he_relay_finish(frame, &frame->paths, false, false);
            he_canonical_pop();
            return;
        }
        Outcome *prefix = &frame->work.items[frame->index++];
        if (!frame->sourced_match && registers->len > 1u) {
            CettaExprIndex last = registers->len - 1u;
            BindingSet solutions;
            bool ok = match_query_bindings(frame->match_spaces[last], a,
                    registers->source[last], &prefix->env, &solutions);
            outcome_free_fields(prefix);
            if (!ok) {
                eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
                return;
            }
            for (CettaIndex i = 0u; i < solutions.len; i++)
                outcome_set_add(&frame->child, atom_unit(a), &solutions.items[i]);
            binding_set_free(&solutions);
        } else
            outcome_set_add_existing_move(&frame->child, prefix);
        frame->head_index = 0u;
        frame->phase = 4u;
    }
    if (frame->phase == 4u) {
        if (frame->head_index == frame->child.len) {
            outcome_set_free(&frame->child);
            outcome_set_init(&frame->child);
            frame->phase = 3u;
            return;
        }
        Outcome *solution = &frame->child.items[frame->head_index++];
        MatchVisibleVarSet visible;
        match_visible_var_set_init(&visible);
        bool valid = true;
        for (CettaExprIndex i = 0u; valid && i < registers->len; i++)
            valid = collect_match_visible_vars_rec(registers->source[i], &visible);
        Bindings projected;
        bindings_init(&projected);
        valid = valid && project_match_visible_bindings(a, &visible, &solution->env, &projected);
        match_visible_var_set_free(&visible);
        if (!valid) {
            bindings_free(&projected);
            return;
        }
        if (registers->len > 1u)
            match_chain_note_progress((uint32_t)registers->len, "canonical");
        Atom *body = bindings_apply_if_vars(&projected, a, frame->live[0]);
        if (frame->match_certifying &&
            !match_body_shown_pure(frame->space, body)) {
            bindings_free(&projected);
            he_canonical_match_replan(frame);
            return;
        }
        /* A write takes effect when its body runs.  A removal from a space
         * the match reads names the stored atom by its source variables; a
         * write to another space defers that space's secondary index upkeep
         * until the match finishes. */
        Space *target = match_result_target_space(body, a);
        bool queried = match_result_targets_any_query_space(
            target, frame->match_spaces, (uint32_t)registers->len);
        SymbolId head = atom_head_symbol_id(body);
        if (queried && (head == g_builtin_syms.remove_atom ||
                        head == g_builtin_syms.mork_remove_atom)) {
            Atom *restored =
                space_match_backend_restore_opening_provenance(a, body);
            if (restored)
                body = restored;
        }
        if (!frame->preserve_bindings && !queried)
            (void)deferred_space_set_add(&frame->deferred_spaces, target);
        /* match's range is %Undefined% (he_canonical_undefined_range_demand). */
        HeCanonicalFrame *body_frame = he_canonical_push(HE_CANONICAL_CALLER, frame->space, a,
            body, he_canonical_undefined_range_demand(frame), frame->fuel, &projected,
            frame->preserve_bindings, he_relay_sink(frame, &frame->paths));
        /* Template substitution continues the established invocation.
         * A local binder in its syntax is not a new caller variable.
         * Keep the incoming matcher refinements, while carrying the
         * original scope through interpretation and return. */
        if (body_frame)
            body_frame->query_closed |= frame->query_closed;
        bindings_free(&projected);
        return;
    }
}

static HeCanonicalDynamic he_canonical_current_dynamic(void) {
    return (HeCanonicalDynamic){.options = *active_eval_options_const(), .depth = g_metta_eval_depth,
        .demand_present = g_eval_observation_demand_present, .demand = g_eval_observation_demand};
}

/* Reconstruct the destination caller's current enclosing dynamic extent.
 * Committed option changes stay live; only scopes crossed by this return are
 * unwound. The producer's scopes remain owned until its next activation. */
static HeCanonicalDynamic he_canonical_return_dynamic(HeCanonicalFrame *destination) {
    HeCanonicalDynamic context = he_canonical_current_dynamic();
    for (CettaOwnedFrameLink *link = g_he_canonical_driver->stack.top;
            link && link != &destination->link; link = link->next) {
        HeCanonicalFrame *frame = (HeCanonicalFrame *)link;
        if (frame->saved_context) context = *frame->saved_context;
        if (frame->saved_options) context.options = *frame->saved_options;
        if (frame->evaluation_depth.entered) { assert(context.depth); context.depth--; }
        if (frame->observation.entered) {
            context.demand_present = frame->observation.previous_present;
            context.demand = frame->observation.previous;
        }
    }
    return context;
}

static bool he_canonical_complete_instruction_return(HeCanonicalFrame *frame) {
    if (frame->delivery_pending || frame->path_index >= frame->work.len ||
        eval_unwinding() || eval_cancel_check()) return false;
    __attribute__((cleanup(he_canonical_consumed_source_release)))
    HeCanonicalConsumedSource consumed = {.set = &frame->work,
        .position = &frame->path_index, .index = frame->path_index, .discard_drained = true};
    Outcome *source = &frame->work.items[frame->path_index++];
    Atom *value = outcome_atom_materialize(frame->arena, source);
    HeInstructionCompletion completion = he_instruction_completion(
        frame->arena, value, frame->type, frame->control.operation, frame->typed, false);
    if (completion == HE_INSTRUCTION_OMIT) return true;
    if (completion == HE_INSTRUCTION_HELD) {
        outcome_set_add_existing(&frame->paths, source);
        return true;
    }
    if (completion == HE_INSTRUCTION_REFUSAL) {
        if (frame->typed) value = he_instruction_refusal_readback(frame->live[0], frame->atom, frame->control);
        he_instruction_publish_return(&frame->paths, source, value);
        return true;
    }
    HeCanonicalDynamic current = he_canonical_current_dynamic();
    HeCanonicalDynamic caller = he_canonical_return_dynamic(frame);
    HeCanonicalFrame *delivery = he_canonical_push(HE_CANONICAL_RETURN_CONTEXT,
        frame->space, frame->arena, value, frame->type, frame->fuel, NULL, true, &frame->paths);
    if (!delivery) return true;
    delivery->target_owner = frame;
    delivery->saved_context = malloc(sizeof(*delivery->saved_context));
    if (!delivery->saved_context) {
        eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_CAPACITY);
        he_canonical_pop();
        return true;
    }
    *delivery->saved_context = current;
    delivery->delivery_owner = frame;
    frame->delivery_pending = true;
    *active_eval_options() = caller.options;
    g_metta_eval_depth = caller.depth;
    g_eval_observation_demand_present = caller.demand_present;
    g_eval_observation_demand = caller.demand;
    if (!he_instruction_complete_open(frame->space, frame->arena, source, value,
                                      frame->type, &frame->paths))
        he_canonical_push(HE_CANONICAL_CALLER, frame->space, frame->arena,
            value, frame->type, frame->fuel, &source->env, frame->preserve_bindings, &frame->paths);
    return true;
}

static void he_canonical_resume_instruction(HeCanonicalFrame *frame) {
    Arena *a = frame->arena;
    SymbolId head = atom_head_symbol_id(frame->atom);
    CettaControlOperationPlan control = frame->control;
    CettaExprLen arity = frame->atom->kind == ATOM_EXPR && frame->atom->expr.len
        ? expr_nargs(frame->atom) : 0u;
    if (!he_instruction_control_valid(control, arity)) {
        eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_HOST_FAILURE);
        he_canonical_pop();
        return;
    }
    bool source_chain = frame->typed && control.operation == CETTA_CONTROL_SEQUENCE &&
        expr_arg(frame->atom, control.first)->kind == ATOM_VAR &&
        !he_minimal_instruction(expr_arg(frame->atom, control.source)) &&
        !active_profile_uses_rust_he_compat_semantics();
    if (!frame->phase) {
        if (source_chain) {
            frame->phase = 1u;
            frame->observation = eval_observation_operand_enter();
            he_canonical_push(HE_CANONICAL_CALLER, frame->space, a,
                expr_arg(frame->atom, control.source), NULL, frame->fuel,
                &frame->env, true, &frame->child);
        } else {
            frame->phase = 2u;
            he_instruction_push(&frame->instructions,
                frame->typed && head == g_builtin_syms.superpose
                    ? HE_INSTRUCTION_RAW : HE_INSTRUCTION_RUN,
                frame->space, a, frame->atom, frame->fuel,
                &frame->env, &frame->work, &control, frame->live[0]);
        }
        return;
    }
    if (frame->phase == 1u) {
        eval_observation_demand_leave(&frame->observation);
        if (frame->index >= frame->child.len) {
            frame->phase = he_retained_execution_active() ? 5u : 3u;
            frame->index = 0u;
        } else {
            Outcome *source = &frame->child.items[frame->index++];
            Atom *value = outcome_atom_materialize(a, source);
            Atom *body = instantiate_template_variable_once(a,
                expr_arg(frame->atom, control.last), expr_arg(frame->atom, control.first)->var_id,
                value);
            frame->phase = 2u;
            he_instruction_push(&frame->instructions, HE_INSTRUCTION_RUN,
                frame->space, a, body, frame->fuel, &source->env, &frame->work, NULL, NULL);
        }
        return;
    }
    if (frame->phase == 2u) {
        if (he_retained_execution_active()) {
            if (he_canonical_complete_instruction_return(frame)) return;
            if (frame->delivery_pending) return;
            if (frame->instructions.top) {
                HeInstructionFrame *instruction = (HeInstructionFrame *)frame->instructions.top;
                HeInstructionFrame *owner = instruction->target_owner;
                he_instruction_resume(&frame->instructions);
                he_instruction_forward_returns(owner);
                he_instruction_forward_returns((HeInstructionFrame *)frame->instructions.top);
            } else frame->phase = source_chain ? 1u : 5u;
            return;
        }
        if (frame->instructions.top) {
            he_instruction_resume(&frame->instructions);
            return;
        }
        frame->phase = source_chain ? 1u : 3u;
        return;
    }
    if (frame->phase == 3u) {
        if (frame->typed && frame->selected && frame->work.len == 1u &&
            !frame->work.items[0].delayed && !eval_unwinding()) {
            Outcome *source = &frame->work.items[0];
            Atom *value = outcome_atom_materialize(a, source);
            if (he_instruction_completion(a, value, frame->type, control.operation,
                                          true, true) ==
                    HE_INSTRUCTION_TAIL) {
                frame->phase = 5u;
                he_canonical_tail_push(frame, frame->atom, value, frame->type,
                    &source->env, &frame->paths);
                return;
            }
        }
        frame->phase = 4u;
        frame->index = 0u;
    }
    if (frame->phase == 4u) {
        if (frame->index >= frame->work.len) {
            frame->phase = 5u;
        } else {
            Outcome *source = &frame->work.items[frame->index++];
            Atom *value = outcome_atom_materialize(a, source);
            HeInstructionCompletion completion = he_instruction_completion(
                a, value, frame->type, control.operation, frame->typed, false);
            if (completion == HE_INSTRUCTION_OMIT)
                return;
            if (completion == HE_INSTRUCTION_REFUSAL) {
                if (frame->typed)
                    value = he_instruction_refusal_readback(
                        frame->live[0], frame->atom, control);
                he_instruction_publish_return(&frame->paths, source, value);
            } else if (completion == HE_INSTRUCTION_HELD) {
                outcome_set_add_existing(&frame->paths, source);
            } else if (!he_instruction_complete_open(frame->space, a, source, value,
                                                     frame->type, &frame->paths)) {
                he_canonical_push(HE_CANONICAL_CALLER, frame->space, a,
                    value, frame->type, frame->fuel, &source->env,
                    frame->preserve_bindings, &frame->paths);
            }
            return;
        }
    }
    if (frame->phase == 5u) {
        he_canonical_publish(frame, &frame->paths, false);
        he_canonical_pop();
    }
}

static void he_canonical_resume_provider(HeCanonicalFrame *frame) {
    if (__builtin_expect(g_he_hoist_active_count != 0u, 0))
        g_he_hoist_impure_clock++;
    CettaEvalCompletion completion = CETTA_EVAL_COMPLETE;
    if (!frame->phase) {
        frame->provider = malloc(sizeof(*frame->provider));
        if (!frame->provider) {
            eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_CAPACITY);
            he_canonical_pop();
            return;
        }
        *frame->provider = (CettaOwnedExecution){0};
        CettaInvocation invocation = {.head = binding_value_from_atom(frame->atom->expr.elems[0]),
            .supplied = {.atoms = frame->atom->expr.elems + 1u, .count = frame->atom->expr.len - 1u}};
        if (!cetta_foreign_provider_open(frame->space, &invocation, frame->provider, &completion) ||
            completion != CETTA_EVAL_COMPLETE) {
            eval_mark_interrupted(completion == CETTA_EVAL_COMPLETE ? CETTA_EVAL_INCOMPLETE_HOST_FAILURE : completion);
            he_canonical_pop();
            return;
        }
        frame->phase = 1u;
    }
    const CettaOwnedReturn *returned = NULL;
    CettaOwnedExecutionStep step = cetta_owned_execution_loan(frame->provider, &returned);
    if (step == CETTA_OWNED_EXECUTION_PAUSED) return;
    if (step != CETTA_OWNED_EXECUTION_RETURN) {
        completion = frame->provider->completion;
        if (step != CETTA_OWNED_EXECUTION_COMPLETE && completion == CETTA_EVAL_COMPLETE)
            completion = CETTA_EVAL_INCOMPLETE_HOST_FAILURE;
        if (completion != CETTA_EVAL_COMPLETE) eval_mark_interrupted(completion);
        he_canonical_pop();
        return;
    }
    if (returned->environment || !cetta_call_outcome_shape_valid(returned->outcome)) {
        eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_HOST_FAILURE);
        he_canonical_pop();
        return;
    }
    CettaCallOutcome outcome;
    if (!cetta_foreign_provider_copy_return(frame->arena, returned->outcome, &outcome)) {
        eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_CAPACITY);
        he_canonical_pop();
        return;
    }
    if (outcome.kind == CETTA_CALL_FAILURE) {
        he_canonical_pop();
        return;
    }
    if (outcome.kind == CETTA_CALL_RAISED) {
        Atom *error_value = cetta_foreign_he_error_value(frame->arena, frame->atom, outcome.term);
        if (error_value) outcome = cetta_call_completed_value(error_value);
        else {
            petta_eval_raise(outcome.term);
            he_canonical_pop();
            return;
        }
    }
    Atom *expression = NULL;
    bool handled = sequence_native_call(frame->space, frame->arena, outcome, true,
        frame->type, &frame->env, frame->target, &expression);
    if (!handled) eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_HOST_FAILURE);
    if (outcome.kind == CETTA_CALL_RAISED || !handled || !cetta_owned_execution_accept(frame->provider))
        he_canonical_pop();
}

/* The frame switch and the following last-call test both run on each
 * ordinary step. Keep their single call sites in the driver. */
static inline __attribute__((always_inline)) void he_canonical_resume(
    HeCanonicalFrame *frame) {
    switch (frame->kind) {
    case HE_CANONICAL_BIND: he_canonical_resume_bind(frame); break;
    case HE_CANONICAL_EVALUATE: he_canonical_resume_evaluate(frame); break;
    case HE_CANONICAL_CALLER: he_canonical_resume_caller(frame); break;
    case HE_CANONICAL_DISPATCH: he_canonical_resume_dispatch(frame); break;
    case HE_CANONICAL_ARGUMENTS: he_canonical_resume_arguments(frame); break;
    case HE_CANONICAL_TUPLE: he_canonical_resume_tuple(frame); break;
    case HE_CANONICAL_RESULT:
        if (frame->phase == 2u) {
            if (frame->index >= frame->work.len)
                he_canonical_pop();
            else {
                Outcome *seed = &frame->work.items[frame->index++];
                he_canonical_result_push(frame,
                    result_eval_type_hint(frame->type, outcome_preview_atom(seed)),
                    seed, frame->target);
            }
        } else
            he_canonical_resume_result(frame);
        break;
    case HE_CANONICAL_CONTROL: he_canonical_resume_control(frame); break;
    case HE_CANONICAL_PATTERN: he_canonical_resume_pattern(frame); break;
    case HE_CANONICAL_INSTRUCTION: he_canonical_resume_instruction(frame); break;
    case HE_CANONICAL_MATCH: he_canonical_resume_match(frame); break;
    case HE_CANONICAL_SPACE: he_canonical_resume_space(frame); break;
    case HE_CANONICAL_STATE: he_canonical_resume_state(frame); break;
    case HE_CANONICAL_RETURN_CONTEXT: he_canonical_pop(); break;
    case HE_CANONICAL_PROVIDER: he_canonical_resume_provider(frame); break;
    case HE_CANONICAL_READER: he_canonical_resume_reader(frame); break;
    case HE_CANONICAL_CAPTURE:
        if (!frame->phase) {
            CaptureClosure *closure = frame->atom->expr.elems[0]->ground.ptr;
            frame->saved_options = malloc(sizeof(*frame->saved_options));
            if (!frame->saved_options) {
                eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_CAPACITY);
                he_canonical_pop();
                return;
            }
            *frame->saved_options = *active_eval_options_const();
            *active_eval_options() = closure->options;
            frame->phase = 1u;
            he_canonical_push(HE_CANONICAL_CALLER,
                frame->space, frame->arena, expr_arg(frame->atom, 0u),
                NULL, frame->fuel, &frame->env,
                frame->preserve_bindings, &frame->child);
        } else {
            he_canonical_publish(frame, &frame->child, false);
            he_canonical_pop();
        }
        break;
    case HE_CANONICAL_CALL:
        if (frame->phase) {
            he_frame_mark_answers(frame, &frame->child);
            he_relay_finish(frame, &frame->child, false, false);
            he_canonical_pop();
        } else {
            frame->phase = 1u;
            OutcomeSet *sink = he_relay_sink(frame, &frame->child);
            if (frame->place_scope != 0u) {
                if (frame->atom && frame->atom->kind == ATOM_VAR) {
                    Atom *bound = he_canonical_place_lookup(
                        g_he_canonical_driver, frame->place_scope,
                        frame->atom->var_id);
                    if (bound)
                        frame->atom = bound;
                }
                if (frame->type && atom_has_vars(frame->type))
                    frame->type = he_canonical_place_materialize(
                        g_he_canonical_driver, frame->place_scope,
                        frame->arena, frame->type);
            }
            bool has_place_vars = frame->place_scope != 0u &&
                frame->atom && frame->atom->kind == ATOM_EXPR &&
                atom_has_vars(frame->atom);
            if (atom_is_he_evaluated(frame->atom)) {
                Atom *mat = has_place_vars
                    ? he_canonical_place_materialize(
                          g_he_canonical_driver, frame->place_scope,
                          frame->arena, frame->atom)
                    : frame->atom;
                if (mat == frame->atom) {
                    he_answer_evaluated(frame, frame->atom, frame->type, true,
                        &frame->env, sink);
                    he_canonical_retire_input_roots(frame);
                    break;
                }
                frame->atom = mat;
                has_place_vars = frame->place_scope != 0u &&
                    frame->atom && frame->atom->kind == ATOM_EXPR &&
                    atom_has_vars(frame->atom);
            }
            if (!has_place_vars &&
                he_value_certified(frame->space, frame->fuel, frame->atom,
                    frame->type)) {
                outcome_set_add(sink, he_answer_as_value(frame->arena,
                    frame->atom), &frame->env);
                he_canonical_retire_input_roots(frame);
                break;
            }
            /* Direct scalar arithmetic/comparison leaves like (+ $x0 1) in
             * active lexical places resolve their immediate variable operands
             * and execute natively without pushing dispatch/argument frames. */
            if (has_place_vars && frame->atom->expr.len == 3u &&
                !eval_he_dtt_active() &&
                (!frame->type || atom_is_symbol_id(
                    frame->type, g_builtin_syms.undefined_type))) {
                SymbolId op_id = atom_head_symbol_id(frame->atom);
                if ((op_id == g_builtin_syms.op_plus ||
                     op_id == g_builtin_syms.op_minus ||
                     op_id == g_builtin_syms.op_mul ||
                     op_id == g_builtin_syms.op_div ||
                     op_id == g_builtin_syms.op_mod ||
                     op_id == g_builtin_syms.op_eq ||
                     op_id == g_builtin_syms.op_lt ||
                     op_id == g_builtin_syms.op_gt ||
                     op_id == g_builtin_syms.op_le ||
                     op_id == g_builtin_syms.op_ge) &&
                    !eval_space_has_equations(frame->space, op_id)) {
                    Atom *a1 = frame->atom->expr.elems[1];
                    Atom *a2 = frame->atom->expr.elems[2];
                    if (a1->kind == ATOM_VAR) {
                        Atom *b1 = he_canonical_place_lookup(
                            g_he_canonical_driver, frame->place_scope,
                            a1->var_id);
                        if (b1) a1 = b1;
                    }
                    if (a2->kind == ATOM_VAR) {
                        Atom *b2 = he_canonical_place_lookup(
                            g_he_canonical_driver, frame->place_scope,
                            a2->var_id);
                        if (b2) a2 = b2;
                    }
                    if (a1->kind == ATOM_GROUNDED &&
                        a2->kind == ATOM_GROUNDED &&
                        (a1->ground.gkind == GV_INT ||
                         a1->ground.gkind == GV_FLOAT ||
                         a1->ground.gkind == GV_BOOL) &&
                        (a2->ground.gkind == GV_INT ||
                         a2->ground.gkind == GV_FLOAT ||
                         a2->ground.gkind == GV_BOOL)) {
                        Atom *resolved_op = atom_expr3(
                            frame->arena, frame->atom->expr.elems[0], a1, a2);
                        CettaCallOutcome producer;
                        if (resolved_op &&
                            eval_native_application_on(
                                frame->space, frame->arena, resolved_op,
                                &frame->env, frame->fuel,
                                EVAL_NATIVE_UNTYPED_IMMEDIATE_ARGUMENTS,
                                &producer)) {
                            Atom *val = NULL;
                            if (sequence_native_call(
                                    frame->space, frame->arena, producer,
                                    false, frame->type, &frame->env, sink,
                                    &val)) {
                                he_canonical_retire_input_roots(frame);
                                break;
                            }
                            if (val && val->kind != ATOM_EXPR) {
                                if (!atom_is_legacy_empty_sentinel(val))
                                    outcome_set_add(sink, val, &frame->env);
                                he_canonical_retire_input_roots(frame);
                                break;
                            }
                        }
                    }
                }
            }
            if (!has_place_vars &&
                he_shared_execution_try(frame->space, frame->arena,
                    frame->atom, frame->type, frame->fuel, &frame->env,
                    frame->preserve_bindings, sink)) {
                he_canonical_retire_input_roots(frame);
                break;
            }
            metta_call_impl(frame->space, frame->arena, frame->atom,
                frame->type, frame->fuel, frame->preserve_bindings,
                &frame->env,
#if CETTA_PRIME_EVAL_STACK
                -1,
#endif
                sink);
            he_canonical_retire_input_roots(frame);
        }
        break;
    }
}

static bool he_canonical_forward_completed(HeCanonicalFrame *frame) {
    if (!frame || !frame->active) return false;
    OutcomeSet *source = NULL;
    bool invocation = false, normalize = false, mark = false;
    switch (frame->kind) {
    case HE_CANONICAL_CALL:
    case HE_CANONICAL_BIND:
    case HE_CANONICAL_CALLER:
    case HE_CANONICAL_EVALUATE:
    case HE_CANONICAL_RESULT:
    case HE_CANONICAL_CAPTURE:
        if (frame->phase != 1u) return false;
        source = &frame->child;
        normalize = frame->kind == HE_CANONICAL_BIND || frame->kind == HE_CANONICAL_CALLER ||
            frame->kind == HE_CANONICAL_EVALUATE;
        mark = frame->kind == HE_CANONICAL_CALL || frame->kind == HE_CANONICAL_BIND;
        break;
    case HE_CANONICAL_DISPATCH:
        if (frame->phase != 5u && frame->phase != 7u) return false;
        source = &frame->paths; invocation = true;
        break;
    case HE_CANONICAL_MATCH:
        if (frame->phase < 3u || frame->match_certifying) return false;
        source = &frame->paths;
        break;
    case HE_CANONICAL_CONTROL:
        source = &frame->paths; invocation = true;
        break;
    case HE_CANONICAL_INSTRUCTION:
        if (frame->phase == 2u) {
            he_instruction_forward_returns((HeInstructionFrame *)frame->instructions.top);
            he_canonical_complete_instruction_return(frame);
        } else if (frame->phase < 4u) return false;
        source = &frame->paths;
        break;
    case HE_CANONICAL_PATTERN:
        source = &frame->paths;
        break;
    default: return false;
    }
    CettaCount before = frame->target->len;
    if (mark) he_mark_answers_of(frame->arena, frame->atom, source, frame->child_frontier.seen);
    he_canonical_frontier_publish(frame, source, invocation, normalize, false);
    return frame->target->len > before;
}

static void he_canonical_forward_callers(HeCanonicalFrame *frame) {
    while (frame && he_canonical_forward_completed(frame)) frame = frame->target_owner;
}

/* The last-call rule of this machine.  A frame whose last child is a call in
 * tail position, and which has nothing left to do but publish that child's
 * answers, leaves the stack as soon as a producer stands in for the child,
 * if publishing the producer's answers through the frame gives what the
 * producer publishes itself.  The producer then delivers where the frame
 * would have, so a recursion whose levels end in such calls holds one level
 * of frames however deep it runs.  CETTA_HE_LAST_CALL=0 keeps every frame:
 * the reference this rule must answer as. */
static bool he_last_call_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *setting = getenv("CETTA_HE_LAST_CALL");
        enabled = !setting || strcmp(setting, "1") == 0;
    }
    return enabled;
}

static bool he_bindings_empty(const Bindings *env) {
    return !bindings_has_any_entries(env) && !env->owners;
}

/* Where a frame's last child delivers: its run's buffer, or its own. */
static OutcomeSet *he_last_call_sink(HeCanonicalFrame *frame) {
    if (frame->relay_redirected)
        return frame->delivery->set;
    switch (frame->kind) {
    case HE_CANONICAL_CALL: return &frame->child;
    case HE_CANONICAL_CONTROL:
    case HE_CANONICAL_DISPATCH: return &frame->paths;
    default: return NULL;
    }
}

/* A frame that waits on its last child alone, has published nothing of it,
 * and has nothing to restore when it leaves.  A call has handed its atom to
 * what it scheduled; a control or a dispatch has started the body of its
 * last alternative. */
static bool he_last_call_waiting(HeCanonicalFrame *frame) {
    if (frame->saved_context || frame->saved_options || frame->provider ||
        frame->delivery_pending || frame->instructions.top ||
        frame->argument_initialized || frame->tuple_initialized ||
        frame->owns_registers || frame->observation.entered ||
        frame->evaluation_depth.entered || frame->relay_finished ||
        frame->answers_as_expression)
        return false;
    switch (frame->kind) {
    case HE_CANONICAL_CALL:
        if (frame->phase != 1u)
            return false;
        break;
    case HE_CANONICAL_CONTROL:
    case HE_CANONICAL_DISPATCH:
        if (!frame->tail_waiting)
            return false;
        break;
    default:
        return false;
    }
    OutcomeSet *sink = he_last_call_sink(frame);
    return frame->relay_redirected ? sink->len == frame->range_start
        : !sink->len;
}

/* A producer that has run nothing yet, so it can still deliver elsewhere.
 * Neither kind publishes NotReducible: each answers its own call for it.
 * A dispatch of a pattern-control head becomes a pattern frame, which
 * publishes its bodies' answers as they are, and is no producer here. */
static bool he_last_call_producer(const HeCanonicalFrame *frame) {
    if (frame->kind == HE_CANONICAL_CONTROL)
        return !frame->phase;
    if (frame->kind == HE_CANONICAL_DISPATCH)
        return (!frame->phase && !eval_current_pattern_control_arity(
                    atom_head_symbol_id(frame->atom))) ||
            (frame->phase == 6u && frame->selected);
    return false;
}

/* Whether producer x on top can stand in for b just below it.  b's
 * publication of x's answers must be x's own:
 * - a dispatch that handed its invocation to x, its delivery, publishes
 *   nothing more;
 * - a call publishes its child's answers as they are, or, keeping no
 *   bindings, with each answer's bindings applied and dropped, which x has
 *   done to its own answers when it holds no bindings either;
 * - a control or dispatch publishes an invocation: NotReducible as its call
 *   (x answers none), and with no bindings of its own, either x's answers
 *   as they are, keeping no bindings, or their bindings projected onto what
 *   b's call, types and the answer reach.  Where b's call and types are
 *   ground that is what the answer reaches, a subset of what x keeps, and x
 *   publishes so from then on (*closed); any other projection is not x's.
 *   Bindings of its own b merges with each answer it keeps bindings for.
 *   Where x holds the same ones, x has merged them: the turns of a loop
 *   that runs under the bindings of the expression around it. */
static bool he_last_call_absorbs(HeCanonicalFrame *x, HeCanonicalFrame *b,
    bool *closed) {
    *closed = false;
    if (b->kind == HE_CANONICAL_DISPATCH && b->phase == 8u)
        return x->target == b->target && !b->relay_redirected &&
            !b->owns_delivery;
    if (!he_last_call_waiting(b) || x->target != he_last_call_sink(b))
        return false;
    if (b->kind == HE_CANONICAL_CALL)
        return b->relay_redirected || b->preserve_bindings ||
            (!x->preserve_bindings && he_bindings_empty(&x->env));
    if (x->preserve_bindings != b->preserve_bindings)
        return false;
    bool unbound = he_bindings_empty(&x->env) && he_bindings_empty(&b->env);
    if (!b->preserve_bindings)
        return unbound;
    /* nop publishes each operand answer's bindings directly. */
    if (x->kind == HE_CANONICAL_CONTROL &&
        atom_head_symbol_id(x->atom) == g_builtin_syms.nop)
        return false;
    *closed = b->publish_closed || he_frame_call_closed(b);
    return *closed && (unbound || bindings_eq(&x->env, &b->env));
}

/* x takes b's place: b's target and its owner, b's run, and the root b
 * held for that target.  b's range of the run is x's now. */
static void he_last_call_splice(HeCanonicalDriver *driver,
    HeCanonicalFrame *x, HeCanonicalFrame *b, bool closed) {
    assert(x->link.next == &b->link);
    assert(!(x->owns_delivery && x->delivery == b->delivery));
    if (x->owns_delivery) {
        /* A run on b's own buffer, opened by a call b's child spliced
         * before; that buffer leaves with b and holds nothing. */
        HeDelivery *d = x->delivery;
        assert(!d->set->len);
        free(d->odd);
        free(d->special);
        free(d);
    }
    x->target = b->target;
    x->target_owner = b->target_owner;
    x->delivery = b->delivery;
    x->owns_delivery = b->owns_delivery;
    x->env_settled_above = b->env_settled_above;
    x->publish_closed |= closed;
    eval_gc_root_frame_update_outcome_parent(&x->child_root,
        b->child_root.payload.outcome_continuation.parent_outcomes);
    b->owns_delivery = false;
    b->relay_finished = true;
    x->link.next = b->link.next;
    driver->stack.depth--;
    he_canonical_release(b);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HE_CANONICAL_LAST_CALL);
}

static inline __attribute__((always_inline)) void he_last_call(HeCanonicalDriver *driver) {
    if (driver->retained || !he_last_call_enabled())
        return;
    HeCanonicalFrame *x = (HeCanonicalFrame *)driver->stack.top;
    if (!x || !he_last_call_producer(x))
        return;
    for (;;) {
        HeCanonicalFrame *b = (HeCanonicalFrame *)x->link.next;
        bool closed = false;
        /* The driver's first frame publishes into its caller's set. */
        if (!b || !b->link.next || !he_last_call_absorbs(x, b, &closed))
            return;
        he_last_call_splice(driver, x, b, closed);
    }
}

static void he_canonical_gc_refresh_threshold(HeCanonicalDriver *driver) {
    Arena *a = driver->arena;
    driver->gc_anchor_bytes = arena_mark_accounted_live_bytes(driver->gc_anchor);
    driver->gc_threshold_ready = true;
    if (!eval_gc_enabled() || !eval_gc_can_collect_arena(a) ||
        g_eval_gc.region_arena != a) {
        driver->gc_fast_threshold = SIZE_MAX;
        return;
    }
    /* Monotone lower bound on anchor + cetta_gc_collection_budget(budget,
     * eval_gc_retained_work(gc_survivor_floor_bytes)): retained work is never
     * smaller than gc_survivor_floor_bytes, so live < gc_fast_threshold proves
     * the collection budget cannot be reached yet. */
    size_t floor_budget = cetta_gc_collection_budget(
        g_eval_gc.budget_bytes, driver->gc_survivor_floor_bytes);
    driver->gc_fast_threshold =
        cetta_gc_budget_add(driver->gc_anchor_bytes, floor_budget);
}

static void he_canonical_advance(HeCanonicalDriver *driver) {
    Arena *a = driver->arena;
    if (__builtin_expect(!driver->gc_threshold_ready, 0))
        he_canonical_gc_refresh_threshold(driver);
    if (__builtin_expect(
            arena_accounted_live_bytes(a) >= driver->gc_fast_threshold, 0)) {
        EvalGc *gc = eval_gc_current_ptr();
        if (gc->region_arena == a &&
            gc->external_owner_depth == 0u &&
            eval_gc_budget_reached_with_floor(a, driver->gc_anchor,
                driver->gc_survivor_floor_bytes) &&
            eval_gc_root_chain_is_precise(gc->roots)) {
            uint64_t before = gc->collections;
            eval_gc_collect(a, driver->gc_anchor, NULL, NULL, NULL,
                g_prime_need_episode_owner, &g_prime_need_active,
                &g_prime_need_branch_state_active
#if CETTA_BUILD_WITH_PRIME_CAUSAL_RECEIPTS
                , &g_prime_need_receipt_active
#endif
                );
            if (gc->collections != before) {
                driver->gc_survivor_floor_bytes =
                    arena_accounted_live_bytes(&gc->survivor);
                he_canonical_gc_refresh_threshold(driver);
            }
        }
    }
    HeCanonicalFrame *frame = (HeCanonicalFrame *)driver->stack.top;
    HeCanonicalFrame *owner = frame->target_owner;
    he_canonical_resume(frame);
    if (driver->retained) {
        he_canonical_forward_callers(frame);
        he_canonical_forward_callers(owner);
    } else
        he_last_call(driver);
}

static void he_canonical_dispose(HeCanonicalDriver *driver) {
    while (driver->stack.top) he_canonical_pop();
    he_canonical_place_driver_end(driver);
    while (driver->free_frames) {
        void *next = *(void **)driver->free_frames;
        free(driver->free_frames);
        driver->free_frames = next;
    }
}

static void he_canonical_run(HeCanonicalKind kind, Space *s, Arena *a,
    Atom *atom, Atom *type, int fuel, const Bindings *env,
    bool preserve, bool typed, OutcomeSet *target) {
    /* Authored calls stay on the owned stack. A synchronous external callback
     * can enter another driver while its native caller is still live; retain
     * the physical stack guard at that service boundary. */
    __attribute__((cleanup(eval_c_stack_guard_leave)))
    EvalCStackGuard boundary = {0};
    if (!eval_c_stack_guard_enter(fuel, &boundary)) {
        Bindings empty;
        bindings_init(&empty);
        outcome_set_add(target, atom_error(a, atom, atom_symbol(a, "StackOverflow")),
            env ? env : &empty);
        return;
    }
    EvalGcRegionGuard region = {0};
    HeCanonicalDriver driver = {
        .root_target = target,
        .arena = a,
        .gc_anchor = eval_gc_region_enter(&region, a),
    };
    HeCanonicalDriver *enclosing = g_he_canonical_driver;
    g_he_canonical_driver = &driver;
    he_canonical_place_driver_begin(&driver);
    if (!enclosing)
        he_value_index_open(a);
    HeCanonicalFrame *frame = he_canonical_push(kind, s, a, atom, type,
        fuel, env, preserve, target);
    if (frame)
        frame->typed = typed;
    while (driver.stack.top && !eval_unwinding() && !eval_cancel_check()) {
        he_canonical_advance(&driver);
    }
    he_canonical_dispose(&driver);
    g_he_canonical_driver = enclosing;
    if (!enclosing)
        he_value_index_close();
    eval_gc_region_leave(&region);
}

static bool he_pattern_control_try(Space *s, Arena *a, Atom *atom,
    Atom *type, int fuel, const Bindings *env, bool preserve, OutcomeSet *out) {
    if (eval_current_language_id() != CETTA_LANGUAGE_HE ||
        !eval_current_pattern_control_arity(atom_head_symbol_id(atom)))
        return false;
    if (g_he_canonical_driver)
        he_canonical_push(HE_CANONICAL_PATTERN, s, a, atom, type, fuel, env, preserve, out);
    else
        he_canonical_run(HE_CANONICAL_PATTERN, s, a, atom, type, fuel, env, preserve, false, out);
    return true;
}

static bool he_canonical_bind_try(Space *s, Arena *a, Atom *type,
    Atom *atom, int fuel, const Bindings *env, bool typed, OutcomeSet *os) {
    if (!he_canonical_enabled())
        return false;
    he_canonical_run(HE_CANONICAL_BIND, s, a, atom, type, fuel, env,
        true, typed, os);
    return true;
}

/* HE's metta_call of a typed call whose arguments are already evaluated:
 * its equations, and its result at `range`, without checking the
 * arguments again (the dispatch frame's delivery of one argument tuple). */
static void he_canonical_deliver_ready(Space *s, Arena *a, Atom *call,
    Atom *range, int fuel, const Bindings *env, OutcomeSet *target) {
    __attribute__((cleanup(eval_c_stack_guard_leave)))
    EvalCStackGuard boundary = {0};
    Bindings empty;
    bindings_init(&empty);
    if (!env)
        env = &empty;
    if (!eval_c_stack_guard_enter(fuel, &boundary)) {
        outcome_set_add(target, atom_error(a, call, atom_symbol(a, "StackOverflow")),
            env);
        return;
    }
    EvalGcRegionGuard region = {0};
    HeCanonicalDriver driver = {
        .root_target = target,
        .arena = a,
        .gc_anchor = eval_gc_region_enter(&region, a),
    };
    HeCanonicalDriver *enclosing = g_he_canonical_driver;
    g_he_canonical_driver = &driver;
    he_canonical_place_driver_begin(&driver);
    if (!enclosing)
        he_value_index_open(a);
    Atom *demand = he_type_result_demand(a, range);
    HeCanonicalFrame *frame = he_canonical_push(HE_CANONICAL_DISPATCH, s, a,
        call, demand, fuel, env, true, target);
    if (frame) {
        frame->selected = true;
        frame->typed = true;
        frame->live[1] = demand;
        outcome_set_add(&frame->child, call, env);
        frame->phase = 6u;
    }
    while (driver.stack.top && !eval_unwinding() && !eval_cancel_check())
        he_canonical_advance(&driver);
    he_canonical_dispose(&driver);
    g_he_canonical_driver = enclosing;
    if (!enclosing)
        he_value_index_close();
    eval_gc_region_leave(&region);
}

/* A typed call the shared machine reached with its arguments evaluated (a
 * STRICT_APPLICATION of he_dispatch_host_mode): the prepared machine runs it
 * where it admits it, and the canonical dispatch delivery otherwise. */
static bool he_dispatch_apply_ready(Space *space, Arena *arena,
    const CettaInvocation *invocation, Atom *signature, int fuel,
    const Bindings *environment, OutcomeSet *outcomes, CettaCallOutcome *end) {
    Atom *call = cetta_invocation_materialize(arena, invocation);
    if (!call || call->kind != ATOM_EXPR || !signature ||
        signature->kind != ATOM_EXPR || signature->expr.len < 2u)
        return false;
    Bindings empty;
    bindings_init(&empty);
    const Bindings *outer = environment ? environment : &empty;
    /* HE's interpret_args evaluates each argument at its formal and returns
     * one that answered an error as the call's answer (return_on_error), the
     * first in order.  The machine cast each argument it evaluated as that
     * argument returned (he_machine_argument_formals). */
    for (CettaExprIndex i = 1u; i < call->expr.len; i++) {
        Atom *argument = bindings_apply_if_vars(outer, arena,
                                                call->expr.elems[i]);
        if (argument && atom_is_error(argument)) {
            outcome_set_add(outcomes, argument, outer);
            return true;
        }
    }
    CettaCallOutcome returned;
    if (prepared_pure_closed_call_try(space, arena, call, fuel, true, false,
            eval_execution_prepared_cache(), &returned)) {
        if (returned.kind == CETTA_CALL_VALUE && returned.term)
            outcome_set_add(outcomes, returned.term, outer);
        else if (returned.kind == CETTA_CALL_INTERRUPTED ||
                 returned.kind == CETTA_CALL_RAISED)
            *end = returned;
        return true;
    }
    if (eval_unwinding() || eval_cancel_check())
        return true;
    he_canonical_deliver_ready(space, arena, call,
        signature->expr.elems[signature->expr.len - 1u], fuel, outer,
        outcomes);
    return true;
}

static bool he_canonical_call_try(Space *s, Arena *a, Atom *atom, Atom *type,
    int fuel, const Bindings *env, bool preserve, OutcomeSet *os) {
    if (!he_canonical_enabled())
        return false;
    he_canonical_run(HE_CANONICAL_CALL, s, a, atom, type, fuel, env,
        preserve, false, os);
    return true;
}
