/* Native workers execute the evaluator's retained task, including its task
 * kind and captured environment. The coordinator alone publishes into the
 * original return frame. Every unfinished child remains that frame's owned
 * producer; finishing an executor episode does not mean source closure. */
typedef enum {
    PRIME_NATIVE_ATTACHMENT_NONE = 0,
    PRIME_NATIVE_ATTACHMENT_FORCE,
    PRIME_NATIVE_ATTACHMENT_EQUATION,
    PRIME_NATIVE_ATTACHMENT_RETURN,
} PrimeNativeAttachment;

#include "prime_owned_execution_types.inc"

typedef struct PrimeNativeRefillItem PrimeNativeRefillItem;

struct PrimeNativeParallel {
    _Atomic size_t references;
    PrimeNativeExecutionSlice execution;
    Arena *resource_owner;
    TermUniverse *resource_universe;
    bool resource_owner_pinned;
    bool executor_retired;
    bool coordinator_only;
    /* Placement restriction without original-world resource authority. */
    bool coordinator_private;
    /* Issued from an actual native return graph. An equation activation is
     * an alternative world; a FORCE attachment owns its one producer. The
     * capsule never retains a pointer to a frame after executor retirement. */
    PrimeNativeAttachment attachment;
    uint64_t force_thunk_id;
    uint64_t force_evaluator_id;
    uint64_t activation_occurrence;
    PrimeNeedSnapshot captured_need;
    EvalContextState context;
    HyperposeThreadBranch world;
    SpaceReadView borrowed_source;
    CettaLibraryContext *borrowed_library;
    uint64_t borrowed_library_revision;
    uint64_t borrowed_symbol_instance;
    PrimeNativeControl *child;
    /* A worker records the exact call it refused, but never mutates an
     * external authority owner. Publication rechecks this call against the
     * coordinator's current authority graph. The worker arenas and spaces
     * remain owned by this parallel slice until that join. */
    Space *authority_refusal_space;
    Arena *authority_refusal_arena;
    Atom *authority_refusal_call;
    bool authority_refusal_recorded;
    bool authority_refusal_ambiguous;
    /* Parent that owns the shared Need claim. Not a second world. */
    PrimeNativeControl *claim_control;
    PrimeNativeWork *dialect_operation;
    CettaSpaceAgenda *resource_provider;
    CettaSpaceAgendaMatch *resource_match;
    CettaNativeCostLedger slice_cost;
    PrimeNativeRefillItem *refill_item;
    VariantBank variants;
    bool variants_ready;
    TempSpaceSet temporary_spaces;
    TempSpaceSet listed_spaces;
    TempSpaceSet created_spaces;
    size_t forwarded;
    size_t barriers_forwarded;
    size_t need_barriers_forwarded;
    uint64_t grant;
    uint64_t wave_remaining;
    bool wave_settled;
    bool descendant_pending;
    bool descendant_refused;
    uint64_t spent;
    uint64_t occurrence;
    uint64_t started_ns;
    uint64_t finished_ns;
    uint32_t worker;
    uint64_t phase;
    bool attempted;
    bool completed;
    bool metered;
#if CETTA_BUILD_WITH_PRIME_CAUSAL_RECEIPTS
    bool history_enabled;
    PrimeNeedReceipt history;
#endif
};

#if CETTA_BUILD_WITH_PRIME_CAUSAL_RECEIPTS
static PrimeNeedReceipt prime_native_parallel_history(const PrimeNativeWork *work) {
    return work->parallel && work->parallel->history_enabled
        ? work->parallel->history : (PrimeNeedReceipt){0};
}
#endif

/* The preparing parent owns the search token. A worker's private world is
 * not that space. */
static PrimeNativeControl *prime_native_parallel_claim_owner(PrimeNativeControl *child) {
    if (!child || !child->parallel_owner)
        return NULL;
    return child->parallel_owner->claim_control;
}

typedef struct {
    CettaLibraryContext *library;
    /* Borrowed only for a joined wave. A retained child can outlive
     * the import that lent its parent a private view. */
    const CettaImportAlias *import_aliases;
    bool coordinator;
    bool descendants;
    uint32_t descendant_workers;
    uint64_t descendant_quantum;
    bool receipts;
    _Atomic bool cancelled;
    _Atomic uint32_t active;
    _Atomic uint32_t overlap;
} PrimeNativeParallelRun;

static _Thread_local PrimeNativeParallel *g_prime_native_parallel_current;

static void prime_native_parallel_note_authority_refusal(
        PrimeNativeControl *control,Space *space,Arena *arena,Atom *call) {
    PrimeNativeParallel *parallel=control ? control->parallel_owner : NULL;
    if(!parallel || !control->worker_execution || !space || !arena || !call)
        return;
    if(!parallel->authority_refusal_recorded) {
        parallel->authority_refusal_space=space;
        parallel->authority_refusal_arena=arena;
        parallel->authority_refusal_call=call;
        parallel->authority_refusal_recorded=true;
        return;
    }
    if(parallel->authority_refusal_space!=space ||
        parallel->authority_refusal_arena!=arena ||
        parallel->authority_refusal_call!=call)
        parallel->authority_refusal_ambiguous=true;
}

static void prime_native_parallel_destroy(PrimeNativeParallel *parallel) {
    if (!parallel) return;
    size_t previous = atomic_fetch_sub_explicit(&parallel->references, 1u, memory_order_acq_rel);
    assert(previous > 0u);
    if (previous != 1u) return;
    /* A partial adoption leaves these entries owned by the suspended slice.
     * Release their heap internals while every containing arena is live. */
    TempSpaceSet *pending[] = {&parallel->temporary_spaces, &parallel->listed_spaces, &parallel->created_spaces};
    for (size_t k = 0u; k < 3u; k++) {
        for (CettaCount i = 0u; i < pending[k]->len; i++) {
            EvalTrackedSpace tracked = pending[k]->items[i];
            if (!tracked.space) continue;
            void *base_hold = space_hold_detach(tracked.space);
            if (tracked.petta_program) petta_program_forget_space(tracked.petta_program, tracked.space);
            space_free(tracked.space);
            if (!parallel->world.storage ||
                (!arena_owns_ptr(&parallel->world.storage->persistent_arena, tracked.space) &&
                 !arena_owns_ptr(&parallel->world.storage->eval_arena, tracked.space)))
                free(tracked.space);
            space_lifetime_unpin(base_hold);
        }
        free(pending[k]->items);
    }
    prime_native_execution_detach(parallel);
    prime_native_control_destroy(parallel->child);
    if (parallel->variants_ready) variant_bank_free(&parallel->variants);
    cetta_native_cost_free(&parallel->slice_cost);
    hyperpose_thread_branch_free(&parallel->world);
    space_read_view_release(&parallel->borrowed_source);
    free(parallel);
}

/* A persistent resource may retain syntax after the executor is retired.
 * Program catalogs belong to the library, whose teardown precedes the final
 * persistent arena release. End those borrowed cache associations while the
 * executor still has library authority; keep the actual resource world. */
static void prime_native_parallel_retire(PrimeNativeParallel *parallel) {
    if (!parallel || parallel->executor_retired) return;
    parallel->executor_retired = true;
    __attribute__((cleanup(eval_shared_transition_scope_leave)))
    bool retirement_scope = !cetta_shared_transition_scope_active();
    if (retirement_scope) cetta_shared_transition_scope_enter();
    CETTA_SCOPED_SHARED_TRANSITION(retirement_transition);
    if (parallel->world.storage) {
        for (CettaCount i = 0u; i < parallel->world.storage->owned_spaces.len; i++) {
            HyperposeOwnedSpace *owned = &parallel->world.storage->owned_spaces.items[i];
            if (owned->petta_program) {
                petta_program_forget_space(owned->petta_program, owned->space);
                petta_program_lifetime_release(owned->petta_program);
                owned->petta_program = NULL;
            }
        }
    }
    TempSpaceSet *pending[] = {&parallel->temporary_spaces, &parallel->listed_spaces, &parallel->created_spaces};
    for (size_t k = 0u; k < 3u; k++) {
        for (CettaCount i = 0u; i < pending[k]->len; i++) {
            EvalTrackedSpace *tracked = &pending[k]->items[i];
            if (tracked->petta_program) {
                petta_program_forget_space(tracked->petta_program, tracked->space);
                tracked->petta_program = NULL;
            }
        }
    }
    prime_native_parallel_destroy(parallel);
}

static void prime_native_parallel_storage(const PrimeNativeParallel *parallel,
        CettaStorageCensus *census) {
    if (!parallel || !cetta_storage_object(census, parallel, sizeof(*parallel),
                                           CETTA_STORAGE_BLOCK)) return;
    cetta_storage_schedule(census, parallel->child, prime_native_control_storage_census);
    if (parallel->world.storage) {
        arena_storage_census(&parallel->world.storage->persistent_arena, census);
        arena_storage_census(&parallel->world.storage->eval_arena, census);
        term_universe_storage_census(&parallel->world.storage->term_universe, census);
    }
    registry_storage_census(&parallel->world.registry, census);
    if(parallel->borrowed_source.root.space)
        space_read_view_storage_census(&parallel->borrowed_source,census);
    if (parallel->variants_ready) {
        arena_storage_census(&parallel->variants.arena, census);
        hashcons_storage_census(&parallel->variants.hashcons, census);
    }
    bindings_storage_census(&parallel->world.capture_env, census);
    prime_need_snapshot_storage_census(&parallel->captured_need, census);
    if (parallel->world.storage) {
        cetta_storage_array(census, parallel->world.storage->owned_spaces.items,
            parallel->world.storage->owned_spaces.cap, sizeof(*parallel->world.storage->owned_spaces.items), 0u);
    }
    cetta_storage_array(census, parallel->slice_cost.events,
        parallel->slice_cost.capacity, sizeof(*parallel->slice_cost.events), 0u);
    if (parallel->world.storage) {
        for (CettaCount i = 0u; i < parallel->world.storage->owned_spaces.len; i++) {
            const Space *space = parallel->world.storage->owned_spaces.items[i].space;
            if (!arena_owns_ptr(&parallel->world.storage->persistent_arena, space) &&
                !arena_owns_ptr(&parallel->world.storage->eval_arena, space) &&
                (!parallel->child || !arena_owns_ptr(&parallel->child->storage, space)))
                cetta_storage_object(census, space, sizeof(*space), CETTA_STORAGE_BLOCK);
            space_storage_census(space, census);
        }
    }
    const TempSpaceSet *pending[] = {&parallel->temporary_spaces, &parallel->listed_spaces, &parallel->created_spaces};
    for (size_t k = 0u; k < 3u; k++) {
        cetta_storage_array(census, pending[k]->items, pending[k]->cap, sizeof(*pending[k]->items), 0u);
        for (CettaCount i = 0u; i < pending[k]->len; i++)
            space_storage_census(pending[k]->items[i].space, census);
    }
}

/* Captured unresolved support is transported only with an issued native
 * attachment. Actual demands for it rendezvous on the coordinator;
 * this traversal does not force a lazy subterm to make it eligible. */
static bool prime_native_parallel_support_admitted(const PrimeNeedSnapshot *snapshot,
        Atom *expression, PrimeNativeAttachment attachment, uint64_t evaluator_id) {
    PrimeEvalStackSupportBuffer scan;
    prime_eval_stack_support_buffer_init(&scan);
    OutcomePreviewSeen seen;
    outcome_preview_seen_init(&seen);
    bool safe = prime_eval_stack_support_buffer_push(&scan, expression);
    for (size_t i = 0u; safe && i < scan.len; i++) {
        Atom *atom = scan.items[i];
        if (outcome_preview_seen_contains(&seen, atom)) continue;
        if (!atom || !outcome_preview_seen_add(&seen, atom)) { safe = false; break; }
        if (atom->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID) {
            safe = false; break;
        }
        if (atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_PRIME_NEED_CAPABILITY) {
            uint64_t cell;
            PrimeNeedCellView value;
            safe = prime_need_ref_belongs_to(atom, snapshot, &cell) &&
                prime_need_snapshot_lookup(snapshot, cell, &value);
            if (safe && (value.cache_state == PRIME_NEED_CACHE_VALUE ||
                         value.cache_state == PRIME_NEED_CACHE_STABLE_FAULT))
                safe = prime_eval_stack_support_buffer_push(&scan, value.cached);
            else if (safe && value.cache_state == PRIME_NEED_CACHE_EMPTY)
                safe = attachment != PRIME_NATIVE_ATTACHMENT_NONE;
            else if (safe)
                safe = attachment == PRIME_NATIVE_ATTACHMENT_FORCE &&
                    value.evaluator_id == evaluator_id;
        } else if (atom->kind == ATOM_GROUNDED) {
            GroundedKind kind = atom->ground.gkind;
            safe = kind == GV_INT || kind == GV_FLOAT || kind == GV_BOOL ||
                kind == GV_STRING || kind == GV_BIGINT || kind == GV_RATIONAL;
        } else if (atom->kind == ATOM_VAR) {
            safe = false;
        } else if (atom->kind == ATOM_EXPR) {
            for (CettaExprIndex j = 0u; safe && j < atom->expr.len; j++)
                safe = prime_eval_stack_support_buffer_push(&scan, atom->expr.elems[j]);
        }
    }
    prime_eval_stack_support_buffer_free(&scan);
    outcome_preview_seen_free(&seen);
    return safe;
}

static void prime_native_restore_hashcons(HashConsTable **previous) {
    g_hashcons = *previous;
}

/* Only the initial BIND of this actual FORCE receives the attachment. The
 * finish frame relays its whole returned world into the original producer.
 * Neither equal values nor equal cell IDs establish this ownership. */
static PrimeEvalStackFrame *prime_native_force_owner(const PrimeNativeWork *work) {
    const PrimeEvalStackTask *task = &work->task;
    PrimeEvalStackFrame *finish = work->parent;
    PrimeEvalStackFrame *force = finish ? finish->control_parent : NULL;
    if (!finish || finish->kind != PRIME_EVAL_STACK_FRAME_BIND_FINISH ||
        task->kind != PRIME_EVAL_STACK_TASK_BIND ||
        task->target != &finish->child || !force ||
        force->kind != PRIME_EVAL_STACK_FRAME_FORCE ||
        finish->target != &force->child || force->control_force_detached ||
        force->control_closed || finish->control_closed ||
        force->control_pending != 1u || finish->control_pending != 1u ||
        task->evaluator_id != force->evaluator_id)
        return NULL;
    const PrimeNeedSnapshot *world = bindings_need_view(&task->dynamic_env);
    if (!prime_need_snapshot_is_ancestor(world, &force->evaluating) ||
        !prime_need_snapshot_is_ancestor(&force->evaluating, world))
        return NULL;
    return force;
}

/* The source matcher has already authorized this physical RHS occurrence.
 * Sibling RHSs are alternative derivations, each with its own world and
 * return. This does not issue independent consumers of one FORCE. */
static uint64_t prime_native_equation_attachment(const PrimeNativeWork *work) {
    const PrimeEvalStackTask *task = &work->task;
    const PrimeEvalStackFrame *parent = work->parent;
    if (!parent || parent->kind != PRIME_EVAL_STACK_FRAME_EQUATION_SEARCH ||
        !parent->equation_search || task->kind != PRIME_EVAL_STACK_TASK_CALL ||
        !task->seed_env_initialized || task->target != parent->target ||
        task->evaluator_id != parent->evaluator_id)
        return 0u;
    const PrimeNeedSnapshot *world = bindings_need_view(&task->dynamic_env);
    const PrimeNeedSnapshot *seed = bindings_need_view(&task->seed_env);
    if (!prime_need_snapshot_is_ancestor(world, seed) ||
        !prime_need_snapshot_is_ancestor(seed, world))
        return 0u;
    return bindings_occurrence_token(&task->seed_env);
}

/* Detachment moves this existing task's one counted edge. It cannot create
 * a second caller, invent a new target, or copy a shared return frame. */
static bool prime_native_return_attachment(
        const PrimeNativeControl *owner, const PrimeNativeWork *work) {
    if (work->owner != owner || !work->task.dynamic_env_initialized)
        return false;
    if (work->task.target == &owner->output)
        return true;
    for (const PrimeEvalStackFrame *frame = work->parent; frame;
         frame = frame->control_parent) {
        if (frame->control_notified)
            return false;
        if (frame->child_initialized && work->task.target == &frame->child)
            return true;
    }
    return false;
}

static uint64_t prime_native_monotonic_ns(void);

#include "prime_owned_execution.inc"

/* A private source remains owned by the enclosing parallel packet until
 * child destruction and join. This permits a scheduling representation
 * change; it does not grant immutable borrowing or new call capabilities. */
static bool prime_native_private_capsule_source(PrimeNativeParallel *parallel) {
    if(!parallel || parallel->borrowed_source.root.space || !parallel->world.prepared ||
        !parallel->world.space || !hyperpose_branch_owns_space(&parallel->world,parallel->world.space))return false;
    const PrimeNativeControl *child=parallel->child;
    if(!child || child->parallel_owner!=parallel || child->driver.control!=child ||
        !child->owned_arena || child->driver.arena!=&child->storage ||
        child->source_read.space!=parallel->world.space || !space_read_token_is_current(child->source_read) ||
        child->query_read_count || child->registry_read.incomplete || child->registry_read.stale)return false;
    RegistryReadView registry=child->registry_read;
    return registry_read_view_validate(&registry,&parallel->world.registry);
}

/* The caller or enclosing owned episode retains these services. Tokens
 * detect a changed interpretation; they do not keep any service alive. */
static bool prime_native_parallel_borrowed_current(
        const PrimeNativeParallel *parallel,CettaLibraryContext *library) {
    return parallel && library && parallel->borrowed_source.root.space &&
        parallel->borrowed_library==library &&
        parallel->borrowed_library_revision==cetta_library_petta_admission_revision(library) &&
        parallel->borrowed_symbol_instance==symbol_table_instance_id(g_symbols) &&
        space_read_view_is_current(&parallel->borrowed_source);
}

/* A checked read-only source closure may contain pure calls whose stack
 * service belongs on the coordinator. Keep the private world and receiver;
 * this does not pin or publish persistent effects in the caller's world. */
static bool prime_native_parallel_read_service_admitted(PrimeNativeControl *child,
        Space *space,Arena *arena,Atom *call,const OutcomeSet *target) {
    PrimeNativeParallel *parallel=child?child->parallel_owner:NULL;
    if(!parallel || parallel->child!=child || parallel->resource_owner_pinned ||
        !parallel->world.prepared || g_prime_native_parallel_current!=parallel ||
        g_prime_eval_stack_driver!=&child->driver || child->driver.control!=child ||
        (!child->driver.ordinary_ordered && !child->driver.capsule_stack) ||
        !child->driver.ordinary_shared_source ||
        child->driver.arena!=arena || space!=parallel->world.space ||
        child->source_read.space!=space || g_registry!=&parallel->world.registry ||
        child->failed || child->invalidated || child->driver.capacity_blocked ||
        !prime_native_parallel_borrowed_current(parallel,g_library_context) ||
        !space_read_token_is_current(child->source_read) ||
        !prime_native_control_query_reads_current(child) ||
        !prime_eval_stack_target_is_owned(target) ||
        (target->payload_owner && target->payload_owner!=arena) ||
        !cetta_shared_transition_scope_active() ||
        (!child->worker_execution && !cetta_shared_transition_guard_held_by_current_thread()) ||
        !prime_native_actual_call_allowed(space,arena,call))return false;
    RegistryReadView registry=child->registry_read;
    if (!registry_read_view_validate(&registry,g_registry)) return false;
    /* This admits the retained read-only type service, not the relation's
     * body effects. The current borrowed source and actual-call guard above
     * establish its caller; subsequent body calls retain their own guards.
     * What is known of the relation's safety does not decide this service's
     * authority. */
    SymbolId head = atom_head_symbol_id(call);
    if (head != SYMBOL_ID_NONE && !symbol_id_is_builtin_for(head, eval_current_language_id()) &&
        prime_native_guest_call(space, arena, call) == PRIME_NATIVE_GUEST_REQUIRED &&
        eval_equations_may_match_known_head(space, head))
        return true;
    return petta_program_classify_resolved_call(
        g_library_context->petta_program, space, call) == PETTA_RESOLVED_CALL_MACHINE_LOCAL;
}

/* The optional checker is owned by the already borrowed library context.
 * Its exact space and revision remain a read dependency; no child arena owns
 * it, and no unrelated external space obtains a borrowed lifetime here. */
static bool prime_native_parallel_borrowed_query_current(
        const PrimeNativeParallel *parallel, SpaceReadToken read) {
    if (!prime_native_parallel_borrowed_current(parallel,g_library_context))
        return false;
    const PrimeHolGuest *guest = parallel->borrowed_library->prime_hol_guest;
    return guest && guest->context_ready && !guest->failed &&
        read.space == &guest->space && space_read_token_is_current(read);
}

static bool prime_native_parallel_validate(PrimeNativeControl *,PrimeNativeParallel *);
static void prime_native_need_share_release(PrimeNativeWork *work);

static void prime_native_prepare_meter_note(PrimeNativeControl *owner,
        const HyperposeThreadBranch *branch, bool share_refused,
        const char *share_refusal) {
    if (!owner || !owner->policy.prepare_meter || !branch ||
        !branch->source_prepare_measured)
        return;
    if (share_refused && share_refusal && !owner->prepare_share_refusal)
        owner->prepare_share_refusal = share_refusal;
    if (owner->prepare_copied_bytes > UINT64_MAX - branch->source_copied_bytes)
        owner->prepare_copied_overflow = true;
    else
        owner->prepare_copied_bytes += branch->source_copied_bytes;
    if (branch->source_retained_known) {
        owner->prepare_retained_known = true;
        if (branch->source_retained_bytes > owner->prepare_retained_bytes)
            owner->prepare_retained_bytes = branch->source_retained_bytes;
    }
    if (owner->prepare_share_count || owner->prepare_copy_count) {
        if (branch->source_rows != owner->prepare_source_rows ||
            branch->result_rows != owner->prepare_result_rows)
            owner->prepare_rows_disagree = true;
    }
    if (branch->source_rows > owner->prepare_source_rows)
        owner->prepare_source_rows = branch->source_rows;
    if (branch->result_rows > owner->prepare_result_rows)
        owner->prepare_result_rows = branch->result_rows;
    if (branch->source_shared)
        owner->prepare_share_count++;
    else
        owner->prepare_copy_count++;
    if (share_refused)
        owner->prepare_share_refused++;
}

static bool prime_native_parallel_prepare(PrimeNativeControl *owner,
                                          PrimeNativeWork *work) {
    if(work->licence)return false;
    if (work->parallel && work->parallel->child &&
        work->parallel->child->driver.capsule_stack &&
        (work->parallel->child->driver.capsule_frontier ||
         cetta_native_cost_account_scope() || owner->policy.receipts ||
         cetta_native_cost_observer_active()
#if CETTA_BUILD_WITH_PRIME_CAUSAL_RECEIPTS
         || owner->history.spec.enabled || g_prime_need_recording_scope
#endif
         )) return false;
    if(work->prepared_publication) {
        PrimeNativeParallel *paid=work->parallel;
        /* A full ordinary DFS run may extend an unfinished private sibling
         * while its earlier output awaits logical selection. Its rows and
         * forwarding cursor remain intact; each new slice has a fresh paid
         * interval. No selected return or completed child is run again. */
        if(!owner->driver.ordinary_ordered || !paid ||
            paid->execution.profile!=PRIME_NATIVE_EXECUTION_NONE ||
            paid->resource_provider || work->dialect || paid->coordinator_only ||
            paid->completed || !paid->child || paid->child->failed ||
            paid->child->invalidated || paid->child->effect_pending ||
            paid->child->need_pending || paid->child->driver.capacity_blocked ||
            prime_native_control_closed(paid->child) ||
            prime_native_control_waiting_verdict(paid->child) ||
            !space_read_token_is_current(paid->child->source_read) ||
            !registry_read_view_validate(&paid->child->registry_read,&paid->world.registry) ||
            !prime_native_parallel_validate(owner,paid))return false;
    }
    if(work->resource_step) {
        CettaSpaceAgendaMatch *match=cetta_space_agenda_match_capture(work->resource_provider);
        if(!match)return false;
        if(!work->parallel) {
            work->parallel=calloc(1u,sizeof(*work->parallel));
            if(!work->parallel)return false;
            atomic_init(&work->parallel->references,1u);
            work->parallel->context=eval_context_capture();
            work->parallel->resource_provider=work->resource_provider;
        }
        work->parallel->resource_match=match;
        return true;
    }
    if (work->dialect)
        return native_dialect_parallel_prepare(owner, work);
    /* Extended host calls here construct return frames on the shared
     * parent frontier. Their coefficient/body/fold evaluations are the
     * dialect operations above. Moving the constructor into a private
     * child agenda would change the host's order at allowance boundaries. */
    if (eval_current_language_id() != CETTA_LANGUAGE_PRIME) return false;
    if (!work->task_initialized && work->frame)
        return prime_native_execution_prepare(owner, work);
    if (work->parallel) {
        prime_native_need_share_release(work);
        /* A suspended sharer is still a wave member. Rejecting it here made
         * the producer fall through to one-step coordinator polls, so the
         * thunk never occupied a worker slice. The slice itself returns
         * immediately while need_pending remains set. */
        if (work->parallel->child && work->parallel->child->need_share_waiting &&
            !work->parallel->coordinator_only)
            return true;
        return !work->parallel->coordinator_only && !work->parallel->child->need_pending;
    }
    if (!work->task_initialized || !work->task.target || work->parallel_refused ||
        active_search_table_mode() != CETTA_TABLE_MODE_NONE) return false;
    PrimeEvalStackTask *task = &work->task;
    Arena *arena = owner->driver.arena;
    Atom *expression = bindings_apply_if_vars(&task->dynamic_env, arena, task->atom);
    const PrimeNeedSnapshot *need = bindings_need_view(&task->dynamic_env);
    /* A yielding coordinator call may return a retained computation tied
     * to its original world. Keep that continuation before worker copying.
     * Stateless effects retain the existing actual-call rendezvous. Values
     * do not invoke a head and keep their ordinary transport. */
    if (!expression) return false;
    if ((task->kind == PRIME_EVAL_STACK_TASK_BIND ||
         task->kind == PRIME_EVAL_STACK_TASK_CALL) &&
        !prime_is_completed_value(expression) && !atom_prime_held_is(expression) &&
        !prime_observation_value_barrier(task->space, arena, expression) &&
        !prime_runtime_authored_lambda(task->space, arena, expression)) {
        CettaGsltNativeCallAdvice advice =
            prime_native_call_advice(task->space, arena, expression);
        if (advice.placement == CETTA_GSLT_PLACEMENT_COORDINATOR &&
            advice.progress == CETTA_GSLT_PROGRESS_YIELDING)
            return false;
    }
    PrimeNativeOwnedRegion *region=prime_native_episode_region(owner->owned_top_episode);
    if (region && region->private_data &&
        !prime_native_expression_safe(task->space,arena,expression,need))
        return false;
    PrimeEvalStackFrame *force_owner = prime_native_force_owner(work);
    uint64_t activation = prime_native_equation_attachment(work);
    PrimeNativeAttachment attachment = force_owner ? PRIME_NATIVE_ATTACHMENT_FORCE
        : activation ? PRIME_NATIVE_ATTACHMENT_EQUATION
        : prime_native_return_attachment(owner, work) ? PRIME_NATIVE_ATTACHMENT_RETURN
        : PRIME_NATIVE_ATTACHMENT_NONE;
    if (!expression || !prime_native_parallel_support_admitted(
            need, expression, attachment, task->evaluator_id)) return false;
    /* The expression and captured world cross together. An observation of
     * a suspension reconstructs its source syntax and is not a transport of
     * the cell's memoized choice. */
    PrimeNativeParallel *parallel = calloc(1u, sizeof(*parallel));
    if (!parallel) return false;
    atomic_init(&parallel->references, 1u);
    parallel->resource_owner = eval_persistent_arena();
    parallel->resource_universe = eval_current_term_universe();
    parallel->context = eval_context_capture();
    variant_bank_init(&parallel->variants, (CettaVariantShapeOptions){
        .slot_policy = CETTA_VARIANT_SLOT_FIXED_SPELLING, .slot_name = "$_slot",
        .share_immutable = true,
    });
    parallel->variants_ready = true;
    bool shared_source=owner->driver.ordinary_shared_source &&
        task->space==owner->source_read.space &&
        prime_ordinary_shared_task_admitted(task->space,arena,expression);
    bool share_refused=false;
    bool share_admission_passed=false;
    if(owner->policy.source_share==2u)
        shared_source=false;
    else if(owner->policy.source_share==1u) {
        /* The caller clears. Admission keeps the first reason and must not
         * reset this pointer, or a nested call would erase it. */
        g_prime_share_refusal=NULL;
        bool same_space=task->space==owner->source_read.space;
        if(!same_space)
            prime_share_refuse("source-space");
        shared_source=same_space &&
            prime_ordinary_shared_source_admitted(task->space) &&
            prime_ordinary_shared_task_admitted(task->space,arena,expression);
        share_admission_passed=shared_source;
        share_refused=!shared_source;
    }
    if(shared_source) {
        shared_source=space_read_view_capture(task->space,&parallel->borrowed_source) &&
            space_read_view_has_native_occurrences(&parallel->borrowed_source) &&
            space_read_view_is_current(&parallel->borrowed_source);
        if(!shared_source)space_read_view_release(&parallel->borrowed_source);
        else {
            parallel->borrowed_library=g_library_context;
            parallel->borrowed_library_revision=cetta_library_petta_admission_revision(g_library_context);
            parallel->borrowed_symbol_instance=symbol_table_instance_id(g_symbols);
        }
    }
    if(owner->policy.source_share==1u && !shared_source) {
        share_refused=true;
        if(!g_prime_share_refusal)
            prime_share_refuse(share_admission_passed ? "borrow-view" : "unclassified");
    }
    __attribute__((cleanup(prime_native_restore_hashcons)))
    HashConsTable *previous_hashcons = g_hashcons;
    /* Only preparation/ownership is reused here. Hyperpose's eager branch
     * execution and result observer are not involved. */
    SpaceEquationToken source_equations = space_equation_token(task->space);
    SpaceTheoryToken source_program = space_theory_token(task->space);
    PrimeSymbolWorld symbol_source = prime_symbol_world(task->space, SYMBOL_ID_NONE);
    bool inherited_program=g_prime_symbol_source.program_valid &&
        g_prime_symbol_source.admission==symbol_source.admission &&
        g_prime_symbol_source.instance==symbol_source.instance &&
        g_prime_symbol_source.equations==symbol_source.equations &&
        space_theory_token_matches_live_space(g_prime_symbol_source.program_target,task->space);
    bool direct_program=symbol_source.instance==source_program.instance_id &&
        symbol_source.equations==source_program.equation_revision;
    uint64_t source_declarations=inherited_program ? g_prime_symbol_source.declarations
        : source_program.declaration_revision;
    uint64_t source_base=inherited_program ? g_prime_symbol_source.base_dependency
        : source_program.base_dependency_epoch;
    bool prepared = hyperpose_prepare_thread_branch(&parallel->world, 0u,
        task->space, &owner->registry_read.initial, expression, NULL,
        NULL, shared_source, true, need, NULL);
    prime_native_prepare_meter_note(owner, &parallel->world, share_refused,
        share_refused ? g_prime_share_refusal : NULL);
    if (!prepared ||
        !space_equation_token_matches_live_space(source_equations, task->space) ||
        !space_theory_token_matches_live_space(source_program,task->space) ||
        symbol_source.admission != prime_scoped_judgment_admission_epoch()) {
        prime_native_parallel_destroy(parallel); return false;
    }
    g_hashcons = NULL;
    /* This successful preparation actually copied (or retained) task->space.
     * Keep its logical source coordinates, including a prior worker copy's
     * coordinates. The copied Need heap already uses those cell identities.
     * Later source revalidation is still the owning controller's obligation;
     * it must not rename this captured world into a later live source. */
    parallel->context.symbol_source = (PrimeSymbolSourceProjection){
        .target = space_equation_token(parallel->world.space),
        .program_target = space_theory_token(parallel->world.space),
        .instance = symbol_source.instance,
        .equations = symbol_source.equations,
        .declarations = source_declarations,
        .base_dependency = source_base,
        .admission = symbol_source.admission,
        .program_valid = inherited_program || direct_program,
    };
    for (CettaCount i = 0u; i < parallel->world.storage->owned_spaces.len; i++) {
        if (g_library_context->petta_program &&
            petta_program_lifetime_retain(g_library_context->petta_program))
            parallel->world.storage->owned_spaces.items[i].petta_program = g_library_context->petta_program;
    }
    Bindings captured;
    bindings_init(&captured);
    if (!bindings_clone(&captured, &task->dynamic_env) ||
        !bindings_promote_atoms_to_arena(&captured, &parallel->world.storage->persistent_arena)) {
        bindings_free(&captured);
        prime_native_parallel_destroy(parallel);
        return false;
    }
    parallel->captured_need = *bindings_need_view(&captured);
    PrimeNeedActiveGuard active;
    prime_need_active_enter(&active, &captured);
    Registry *previous_registry = g_registry;
    g_registry = &parallel->world.registry;
    PrimeNativeControl *child = calloc(1u, sizeof(*child));
    parallel->child = child;
    CettaSearchPolicySpec policy = {
        .native_control = true, .all = true, .age_share = 8u,
        .work_budget = UINT64_MAX, .costs = owner->cost_enabled, .workers = 1u,
        .cost_compact = owner->policy.cost_compact,
        .cost_equations = owner->event_cost.equations.enabled,
        .cost_source_only = owner->cost_enabled && !owner->event_cost.native_enabled,
        .receipts = owner->policy.receipts,
        .prepared_node_quantum = owner->policy.prepared_node_quantum,
    };
    bool ready = child && prime_native_control_init(child, parallel->world.space,
        &parallel->world.storage->eval_arena, parallel->world.branch, task->fuel, true,
        (CettaObservationDemand){.completion = CETTA_OBSERVATION_COMPLETE_BAG}, &policy,
        &captured, NULL, NULL);
    g_registry = previous_registry;
    prime_need_active_leave(&active);
    bindings_free(&captured);
    if (!ready || cetta_continuation_hub_length(&child->hub) != 1u) {
        prime_native_parallel_destroy(parallel); return false;
    }
    if (owner->driver.ordinary_ordered) {
        CettaSelectionAutomaton order;
        child->driver.ordinary_ordered=true;
        child->driver.ordinary_shared_source=shared_source;
        child->driver.ordinary_ready_queue=owner->driver.ordinary_ready_queue;
        child->driver.ordinary_refill=owner->driver.ordinary_refill;
        child->driver.ordinary_descendants=owner->driver.ordinary_descendants;
        child->hub.selection_duty=CETTA_SELECTION_DUTY_NONE;
        if (!cetta_selection_automaton_lifo(&order) ||
            !cetta_continuation_hub_switch_schedule(&child->hub,&order)) {
            prime_native_parallel_destroy(parallel);return false;
        }
    }
    child->pure_authority = owner->pure_authority || work->scoring || task->pure_authority;
    child->parallel_owner = parallel;
    child->root_lifetime_id = owner->root_lifetime_id;
    PrimeNativeWork *root = cetta_continuation_hub_at(&child->hub, 0u)->payload;
    /* The child is a new control. Its root task must keep the publication
     * overlay the parent work already carries; a null TLS at prepare time
     * does not mean this body writes the shared base. */
    root->task.kind = task->kind;
    root->task.pure_authority = task->pure_authority;
    root->task.etype = task->etype ? atom_deep_copy(child->driver.arena, task->etype) : NULL;
    root->task.preserve_bindings = task->preserve_bindings;
    root->task.strict_ready_argument = task->strict_ready_argument;
    root->task.evaluator_id = task->evaluator_id;
    /* The child evaluates this one captured task. An advisory result returns
     * only to the original score frame, whose generation check remains on
     * the coordinator. Fuel is the task's semantic path allowance, separate
     * from the observation budget granted to each worker episode. */
    if (task->seed_env_initialized) {
        ready = bindings_clone(&root->task.seed_env, &task->seed_env);
        root->task.seed_env_initialized = ready;
        ready = ready && bindings_promote_atoms_to_arena(&root->task.seed_env, child->driver.arena);
    }
    if (!ready) { prime_native_parallel_destroy(parallel); return false; }
    if (owner->driver.ordinary_ordered && (shared_source || prime_native_private_capsule_source(parallel)) &&
        owner->driver.ordinary_descendants && task->fuel < 0 &&
        !owner->cost_enabled && !owner->policy.receipts &&
        !cetta_native_cost_account_scope() && !cetta_native_cost_observer_active()
#if CETTA_BUILD_WITH_PRIME_CAUSAL_RECEIPTS
        && !owner->history.spec.enabled && !g_prime_need_recording_scope
#endif
        ) {
        (void)prime_ordinary_capsule_stack_start(child);
    }
    if (force_owner) {
        parallel->force_thunk_id = force_owner->thunk_id;
        parallel->force_evaluator_id = force_owner->evaluator_id;
        force_owner->control_force_detached = true;
    }
    parallel->attachment = attachment;
    parallel->activation_occurrence = activation;
    parallel->claim_control = owner;
    work->parallel = parallel;
    return true;
}

static void prime_native_parallel_retain(void *raw) {
    PrimeNativeParallel *parallel = raw;
    size_t previous = atomic_fetch_add_explicit(&parallel->references, 1u, memory_order_relaxed);
    assert(previous > 0u && previous < SIZE_MAX);
}
static void prime_native_parallel_release(void *raw) {
    prime_native_parallel_destroy(raw);
}
static void prime_native_parallel_owner_storage(const void *raw, CettaStorageCensus *census) {
    prime_native_parallel_storage(raw, census);
}

/* Effectful publication can put an identity into a Space or StateCell after
 * the answer Bindings have gone away. Pin the borrowed continuation world at
 * that actual persistent root, using the existing arena owner mechanism. */
static bool prime_native_parallel_pin_effect(PrimeNativeParallel *parallel) {
    if (!parallel || parallel->resource_owner_pinned) return true;
    /* This profile has no retained source/service owner beyond the ordinary
     * synchronous extent. A persistent effect cannot pin a borrowed view. */
    if(parallel->borrowed_source.root.space || parallel->coordinator_private)return false;
    if (!parallel->resource_owner || !arena_retain_owner_with_storage(
            parallel->resource_owner, parallel, prime_native_parallel_retain,
            prime_native_parallel_release, prime_native_parallel_owner_storage)) return false;
    parallel->resource_owner_pinned = true;
    parallel->coordinator_only = true;
    return true;
}

static void prime_native_effect_receipt(PrimeNativeControl *control,
        const char *status, Atom *call) {
    if (!control->policy.receipts) return;
    Arena *arena = control->driver.arena;
    uint64_t producer = control->parallel_owner ? control->parallel_owner->occurrence : 0u;
    Atom *parts[] = {atom_symbol(arena, "NativeEffectBarrier"),
        prime_native_occurrence_atom(arena, producer),
        prime_native_occurrence_atom(arena, control->active_occurrence),
        atom_symbol(arena, status), atom_deep_copy(arena, call)};
    control->effect_barriers = cetta_realloc(control->effect_barriers,
        (control->effect_barrier_count + 1u) * sizeof(*control->effect_barriers));
    control->effect_barriers[control->effect_barrier_count++] = atom_expr(arena, parts, 5u);
}

static void prime_native_need_receipt(PrimeNativeControl *control,
        const PrimeNativeParallel *parallel, const char *status, uint64_t thunk_id) {
    if (!control->policy.receipts) return;
    Arena *arena = control->driver.arena;
    Atom *parts[] = {atom_symbol(arena, "NativeNeedBarrier"),
        prime_native_occurrence_atom(arena, parallel->occurrence),
        prime_native_occurrence_atom(arena, parallel->captured_need.session_id),
        prime_native_occurrence_atom(arena, thunk_id), atom_symbol(arena, status),
        atom_symbol(arena, parallel->attachment == PRIME_NATIVE_ATTACHMENT_FORCE
            ? "Force" : parallel->attachment == PRIME_NATIVE_ATTACHMENT_EQUATION
            ? "Equation" : "Return"),
        prime_native_occurrence_atom(arena, parallel->activation_occurrence
            ? parallel->activation_occurrence : parallel->force_thunk_id
            ? parallel->force_thunk_id : parallel->occurrence)};
    control->need_barriers = cetta_realloc(control->need_barriers,
        (control->need_barrier_count + 1u) * sizeof(*control->need_barriers));
    control->need_barriers[control->need_barrier_count++] = atom_expr(arena, parts, 7u);
}

enum {
    PRIME_NATIVE_NEED_CLAIM_EVALUATING = 1,
    PRIME_NATIVE_NEED_CLAIM_VALUE = 2,
    PRIME_NATIVE_NEED_CLAIM_FAILED = 3,
};

typedef struct PrimeNativeNeedClaim {
    uint64_t session_id;
    uint64_t thunk_id;
    uint64_t authority_id;
    PrimeNativeControl *producer;
    int state;
    PrimeNeedSnapshot base;
    PrimeNeedSnapshot published;
} PrimeNativeNeedClaim;

static PrimeNativeNeedClaim *prime_native_need_claim_find(
        PrimeNativeControl *registry, uint64_t session, uint64_t thunk,
        uint64_t authority) {
    if (!registry) return NULL;
    for (size_t i = 0u; i < registry->need_claim_count; i++) {
        PrimeNativeNeedClaim *claim = &registry->need_claims[i];
        if (claim->state && claim->session_id == session &&
            claim->thunk_id == thunk && claim->authority_id == authority)
            return claim;
    }
    return NULL;
}

static void prime_native_need_claims_storage(const PrimeNativeControl *control,
                                             CettaStorageCensus *census) {
    cetta_storage_array(census, control->need_claims, control->need_claim_cap,
        sizeof(*control->need_claims), 0u);
    for (size_t i = 0u; i < control->need_claim_count; i++) {
        prime_need_snapshot_storage_census(&control->need_claims[i].base, census);
        prime_need_snapshot_storage_census(&control->need_claims[i].published, census);
    }
}

static void prime_native_need_share_trace(const char *why, uint64_t thunk_id);

/* Move the active snapshot forward only along one lineage. Sibling
 * refinements stay where they are. */
static bool prime_native_need_share_install(const PrimeNeedSnapshot *published) {
    PrimeNeedSnapshot active;
    if (!published) return false;
    active = g_prime_need_active;
    if (!prime_need_snapshot_is_ancestor(&active, published) &&
        !prime_need_snapshot_is_ancestor(published, &active))
        return false;
    if (!prime_need_snapshot_merge(&active, published))
        return false;
    g_prime_need_active = active;
    if (g_prime_need_logical_env)
        *bindings_need_mut((Bindings *)g_prime_need_logical_env) = active;
    return true;
}

static inline __attribute__((always_inline)) bool prime_native_need_share_barrier_kernel(
        PrimeNativeControl *control, PrimeNativeParallel *parallel,
        uint64_t thunk_id, const PrimeNeedCellView *current, bool receipts, bool traced) {
    PrimeNativeControl *registry = parallel ? parallel->claim_control : NULL;
    PrimeNativeNeedClaim *claim;
    uint64_t session, authority;
    control->need_share_waiting = false;
    g_prime_need_share_waiting = false;
    if (!registry || !registry->need_claim_mu_ready || !current || !thunk_id)
        return false;
    session = g_prime_need_active.session_id;
    authority = current->authority_id;
    if (pthread_mutex_lock(&registry->need_claim_mu) != 0)
        return false;
    claim = prime_native_need_claim_find(registry, session, thunk_id, authority);
    if (claim && claim->state == PRIME_NATIVE_NEED_CLAIM_VALUE) {
        PrimeNeedSnapshot published = claim->published;
        pthread_mutex_unlock(&registry->need_claim_mu);
        g_prime_need_share_claimed = false;
        if (traced) prime_native_need_share_trace("claim-value", thunk_id);
        if (prime_native_need_share_install(&published))
            control->need_pending = false;
        else {
            /* Incomparable private worlds do not merge. The caller still
             * observes this one published value. */
            g_prime_need_share_value = published;
            g_prime_need_share_value_ready = true;
            if (traced) prime_native_need_share_trace("install-refused", thunk_id);
        }
        return false;
    }
    if (claim && (claim->state == PRIME_NATIVE_NEED_CLAIM_FAILED ||
                  claim->producer == control)) {
        bool failed = claim->state == PRIME_NATIVE_NEED_CLAIM_FAILED;
        pthread_mutex_unlock(&registry->need_claim_mu);
        if (failed)
            g_prime_need_share_claimed = false;
        return false;
    }
    if (claim && claim->state == PRIME_NATIVE_NEED_CLAIM_EVALUATING) {
        pthread_mutex_unlock(&registry->need_claim_mu);
        if (traced) prime_native_need_share_trace("claim-evaluating", thunk_id);
        if (receipts) prime_native_need_receipt(control, parallel, "Suspended", thunk_id);
        control->need_pending = true;
        control->need_share_thunk = thunk_id;
        control->need_share_waiting = true;
        g_prime_need_share_waiting = true;
        g_prime_need_share_claimed = false;
        return true;
    }
    if (registry->need_claim_count == registry->need_claim_cap) {
        size_t cap = registry->need_claim_cap ? registry->need_claim_cap * 2u : 4u;
        PrimeNativeNeedClaim *grown;
        if (cap < registry->need_claim_count + 1u ||
            cap > SIZE_MAX / sizeof(*registry->need_claims)) {
            pthread_mutex_unlock(&registry->need_claim_mu);
            return false;
        }
        grown = realloc(registry->need_claims, cap * sizeof(*grown));
        if (!grown) {
            pthread_mutex_unlock(&registry->need_claim_mu);
            return false;
        }
        memset(grown + registry->need_claim_count, 0,
            (cap - registry->need_claim_count) * sizeof(*grown));
        registry->need_claims = grown;
        registry->need_claim_cap = cap;
    }
    claim = &registry->need_claims[registry->need_claim_count++];
    memset(claim, 0, sizeof(*claim));
    claim->session_id = session;
    claim->thunk_id = thunk_id;
    claim->authority_id = authority;
    claim->producer = control;
    claim->state = PRIME_NATIVE_NEED_CLAIM_EVALUATING;
    claim->base = g_prime_need_active;
    g_prime_need_share_claimed = true;
    pthread_mutex_unlock(&registry->need_claim_mu);
    if (traced) prime_native_need_share_trace("claim-created", thunk_id);
    return false;
}

static void prime_native_need_claim_publish(
        uint64_t thunk_id, const PrimeNeedSnapshot *published) {
    PrimeNativeParallel *parallel = g_prime_native_parallel_current;
    PrimeEvalStackDriver *driver = g_prime_eval_stack_driver;
    PrimeNativeControl *child = driver ? driver->control : NULL;
    PrimeNativeControl *registry = parallel ? parallel->claim_control : NULL;
    PrimeNativeNeedClaim *claim = NULL;
    PrimeNeedSnapshot stable;
    Arena *arena;
    if (!registry || !registry->need_claim_mu_ready || !child || !published || !thunk_id)
        return;
    if (pthread_mutex_lock(&registry->need_claim_mu) != 0)
        return;
    for (size_t i = 0u; i < registry->need_claim_count; i++) {
        PrimeNativeNeedClaim *item = &registry->need_claims[i];
        if (item->state == PRIME_NATIVE_NEED_CLAIM_EVALUATING &&
            item->producer == child && item->thunk_id == thunk_id &&
            item->session_id == published->session_id) {
            claim = item;
            break;
        }
    }
    if (!claim || !prime_need_snapshot_is_ancestor(&claim->base, published)) {
        if (claim) claim->state = PRIME_NATIVE_NEED_CLAIM_FAILED;
        pthread_mutex_unlock(&registry->need_claim_mu);
        return;
    }
    /* A scalar response carries no pending fields or producer-local
     * authority. Compound/lazy responses need their complete returned world
     * and remain on the canonical retained-demand path. */
    PrimeNeedCellView value;
    bool portable = prime_need_snapshot_lookup(published, thunk_id, &value) &&
        value.cache_state == PRIME_NEED_CACHE_VALUE && value.cached &&
        value.cached->kind == ATOM_GROUNDED &&
        (value.cached->ground.gkind == GV_INT || value.cached->ground.gkind == GV_FLOAT ||
         value.cached->ground.gkind == GV_BOOL || value.cached->ground.gkind == GV_STRING ||
         value.cached->ground.gkind == GV_BIGINT || value.cached->ground.gkind == GV_RATIONAL);
    if (!portable) {
        claim->state = PRIME_NATIVE_NEED_CLAIM_FAILED;
        pthread_mutex_unlock(&registry->need_claim_mu);
        return;
    }
    stable = *published;
    arena = registry->driver.arena ? registry->driver.arena : &registry->storage;
    if (!prime_need_snapshot_promote(arena, &stable)) {
        claim->state = PRIME_NATIVE_NEED_CLAIM_FAILED;
        pthread_mutex_unlock(&registry->need_claim_mu);
        return;
    }
    claim->published = stable;
    claim->state = PRIME_NATIVE_NEED_CLAIM_VALUE;
    pthread_mutex_unlock(&registry->need_claim_mu);
}

static void prime_native_need_claim_fail(uint64_t thunk_id) {
    PrimeNativeParallel *parallel = g_prime_native_parallel_current;
    PrimeEvalStackDriver *driver = g_prime_eval_stack_driver;
    PrimeNativeControl *child = driver ? driver->control : NULL;
    PrimeNativeControl *registry = parallel ? parallel->claim_control : NULL;
    if (!registry || !registry->need_claim_mu_ready || !child || !thunk_id)
        return;
    if (pthread_mutex_lock(&registry->need_claim_mu) != 0)
        return;
    for (size_t i = 0u; i < registry->need_claim_count; i++) {
        PrimeNativeNeedClaim *item = &registry->need_claims[i];
        if (item->state == PRIME_NATIVE_NEED_CLAIM_EVALUATING &&
            item->producer == child && item->thunk_id == thunk_id)
            item->state = PRIME_NATIVE_NEED_CLAIM_FAILED;
    }
    pthread_mutex_unlock(&registry->need_claim_mu);
}

static void prime_native_need_claim_abandon(PrimeNativeControl *child) {
    PrimeNativeControl *registry;
    if (!child || !child->parallel_owner || !child->parallel_owner->claim_control)
        return;
    if (!child->failed && !prime_native_control_closed(child))
        return;
    registry = child->parallel_owner->claim_control;
    if (!registry->need_claim_mu_ready)
        return;
    if (pthread_mutex_lock(&registry->need_claim_mu) != 0)
        return;
    for (size_t i = 0u; i < registry->need_claim_count; i++) {
        PrimeNativeNeedClaim *item = &registry->need_claims[i];
        if (item->producer == child && item->state == PRIME_NATIVE_NEED_CLAIM_EVALUATING)
            item->state = PRIME_NATIVE_NEED_CLAIM_FAILED;
    }
    pthread_mutex_unlock(&registry->need_claim_mu);
}

static bool prime_native_need_claim_resolved(
        PrimeNativeControl *registry, PrimeNativeControl *child, uint64_t thunk) {
    bool resolved = false;
    if (!registry || !registry->need_claim_mu_ready || !child || !thunk)
        return false;
    if (pthread_mutex_lock(&registry->need_claim_mu) != 0)
        return false;
    for (size_t i = 0u; i < registry->need_claim_count; i++) {
        PrimeNativeNeedClaim *item = &registry->need_claims[i];
        if (item->thunk_id == thunk && item->producer != child &&
            (item->state == PRIME_NATIVE_NEED_CLAIM_VALUE ||
             item->state == PRIME_NATIVE_NEED_CLAIM_FAILED))
            resolved = true;
    }
    pthread_mutex_unlock(&registry->need_claim_mu);
    return resolved;
}

static void prime_native_need_share_release(PrimeNativeWork *work) {
    PrimeNativeControl *child, *registry;
    if (!work || !work->parallel || !work->parallel->child)
        return;
    child = work->parallel->child;
    if (!child->need_pending || !child->need_share_thunk)
        return;
    registry = work->parallel->claim_control;
    if (!prime_native_need_claim_resolved(registry, child, child->need_share_thunk))
        return;
    child->need_pending = false;
    work->prepared_publication = false;
    work->parallel->completed = false;
}

static bool prime_native_resume_shared_need_frames(PrimeNativeControl *control) {
    PrimeNativeControl *registry;
    PrimeNeedSnapshot published;
    bool ready = false;
    bool failed = false;
    bool resumed = false;
    if (!control || !control->need_share_thunk)
        return false;
    registry = control->parallel_owner ? control->parallel_owner->claim_control : NULL;
    if (!registry || !registry->need_claim_mu_ready)
        return false;
    if (pthread_mutex_lock(&registry->need_claim_mu) != 0)
        return false;
    for (size_t i = 0u; i < registry->need_claim_count; i++) {
        PrimeNativeNeedClaim *item = &registry->need_claims[i];
        if (item->thunk_id == control->need_share_thunk &&
            item->producer != control &&
            (item->state == PRIME_NATIVE_NEED_CLAIM_VALUE ||
             item->state == PRIME_NATIVE_NEED_CLAIM_FAILED)) {
            ready = item->state == PRIME_NATIVE_NEED_CLAIM_VALUE;
            failed = !ready;
            if (ready) published = item->published;
        }
    }
    pthread_mutex_unlock(&registry->need_claim_mu);
    if (!ready && !failed)
        return false;
    for (PrimeEvalStackFrame *frame = control->frames; frame; frame = frame->control_next) {
        CettaCount before_len;
        PrimeNeedCellView view;
        PrimeNeedActiveGuard guard;
        if (!frame->shared_need_wait || frame->control_closed ||
            frame->thunk_id != control->need_share_thunk || !frame->target)
            continue;
        prime_need_active_enter(&guard, frame->env_initialized ? &frame->env : NULL);
        if (failed) {
            /* An abandoned attempt is not an empty answer. Requeue the
             * unpaid source demand in its receiver's retained world. */
            PrimeEvalStackFrame *previous = control->driver.top;
            control->driver.top = frame->control_parent;
            bool queued = prime_eval_stack_schedule_call(frame->space, frame->arena,
                frame->ref, NULL, frame->fuel, true, -1, &frame->env, &frame->env,
                frame->evaluator_id, frame->target);
            control->driver.top = previous;
            if (queued) {
                frame->shared_need_wait = false;
                prime_native_control_frame_closed(control, frame);
                resumed = true;
            } else control->driver.capacity_blocked = true;
            prime_need_active_leave(&guard);
            continue;
        }
        if (prime_need_snapshot_lookup(&published, frame->thunk_id, &view) &&
            (view.cache_state == PRIME_NEED_CACHE_VALUE ||
             view.cache_state == PRIME_NEED_CACHE_STABLE_FAULT)) {
            before_len = frame->target->len;
            frame->shared_need_wait = false;
            /* Comparable worlds take the published extension. An incomparable
             * private world still receives the value, without a second body. */
            if (prime_native_need_share_install(&published))
                prime_need_force_active(frame->space, frame->arena, frame->ref,
                    frame->thunk_id, frame->fuel, frame->target);
            else if (!prime_need_observe_published_value(
                    frame->arena, frame->thunk_id, &published, frame->target))
                frame->shared_need_wait = true;
            if (!frame->shared_need_wait && frame->target->len > before_len) {
                prime_eval_stack_stream_note(frame->target);
                prime_native_control_frame_closed(control, frame);
                resumed = true;
            } else
                frame->shared_need_wait = true;
        }
        prime_need_active_leave(&guard);
    }
    if (resumed) {
        control->need_pending = false;
        control->need_share_thunk = 0u;
        control->need_share_waiting = false;
    }
    return resumed;
}

static void prime_native_need_share_trace(const char *why, uint64_t thunk_id) {
    fprintf(stderr, "[need-share] %s thunk=%llu\n",
        why ? why : "?", (unsigned long long)thunk_id);
    fflush(stderr);
}

/* A scalar rendezvous cannot publish a branching producer or transport a
 * captured lexical/Need world. Reuse the closed pure machine's conservative
 * classifier without executing its program or suppressing native steps. */
static bool prime_native_need_scalar_share_admitted(Space *space, Atom *origin) {
    if (!origin || atom_has_vars(origin) ||
        prime_need_atom_has_observable_ref(origin) ||
        hyperpose_atom_has_thread_local_resource(origin))
        return false;
    CettaPreparedPureExpressionViewFn view =
        prepared_pure_expression_view_for_language(CETTA_LANGUAGE_PRIME);
    if (cetta_prepared_pure_single_result_requires_answer_effect(space, origin, view))
        return false;
    CettaPreparedPureSourceView source =
        prepared_pure_source_view_for_language(CETTA_LANGUAGE_PRIME, origin);
    cetta_native_cost_charge(CETTA_COST_ANALYSIS_STEP, 1u);
    CettaPreparedPureProgram *certificate = cetta_prepared_pure_program_compile_closed(
        space, origin, CETTA_GSLT_PURE_CALL_CALL_BY_NEED, atom_bool, atom_expr,
        cetta_prepared_pure_constructs_expression_always, NULL,
        cetta_prepared_pure_register_view, view, NULL, &source, false,
        active_composition_uses_total_structural_eq(),
        prepared_pure_match_decision_semantics(CETTA_GSLT_PURE_CALL_CALL_BY_NEED), NULL);
    bool admitted = certificate && cetta_prepared_pure_program_is_current(certificate) &&
        cetta_prepared_pure_program_all_heads_determinate(certificate);
    cetta_prepared_pure_program_free(certificate);
    return admitted;
}

static inline __attribute__((always_inline)) bool prime_native_parallel_force_barrier_kernel(
        Space *space, Arena *arena, Atom *ref, uint64_t thunk_id, int fuel,
        OutcomeSet *target, bool receipts, bool traced) {
    PrimeNativeParallel *parallel = g_prime_native_parallel_current;
    PrimeEvalStackDriver *driver = g_prime_eval_stack_driver;
    PrimeNativeControl *control = driver ? driver->control : NULL;
    g_prime_need_share_waiting = false;
    g_prime_need_share_value_ready = false;
    /* A rendezvous shares execution, never grants force authority. Refusal
     * falls through to the ordinary force-denied outcome before a claim is
     * created or a sibling's published value can be observed. */
    uint64_t authorized_thunk = 0u;
    if (!prime_need_ref_belongs_to_with_rights(ref, &g_prime_need_active,
            CETTA_PRIME_NEED_RIGHT_FORCE, &authorized_thunk) ||
        authorized_thunk != thunk_id)
        return false;
    if (!parallel || parallel->attachment == PRIME_NATIVE_ATTACHMENT_NONE || !control ||
        parallel->captured_need.session_id != g_prime_need_active.session_id) {
        if (traced) prime_native_need_share_trace(
            !parallel ? "no-parallel" :
            parallel->attachment == PRIME_NATIVE_ATTACHMENT_NONE ? "attachment-none" :
            !control ? "no-control" : "session-mismatch", thunk_id);
        return false;
    }
    PrimeNeedCellView captured = {0}, current = {0};
    bool captured_ok = prime_need_snapshot_lookup(&parallel->captured_need, thunk_id, &captured);
    bool current_ok = prime_need_snapshot_lookup(&g_prime_need_active, thunk_id, &current);
    if (!captured_ok || !current_ok ||
        captured.authority_id != current.authority_id ||
        current.cache_state == PRIME_NEED_CACHE_VALUE ||
        current.cache_state == PRIME_NEED_CACHE_STABLE_FAULT) {
        const char *why = !captured_ok || !current_ok ? "lookup-miss" :
            captured.authority_id != current.authority_id ? "authority" :
            current.cache_state == PRIME_NEED_CACHE_VALUE ? "local-value" : "local-fault";
        if (traced) prime_native_need_share_trace(why, thunk_id);
        return false;
    }
    /* Self-demand remains the native blackhole. A private producer created
     * after capture has no entry in captured_need and proceeds locally. */
    if (current.cache_state == PRIME_NEED_CACHE_EVALUATING &&
        current.evaluator_id == g_prime_need_evaluator_id)
        return false;
    if (!control->worker_execution) {
        /* One coordinator thread evaluates. It does not suspend on itself. */
        if (traced) prime_native_need_share_trace("coordinator", thunk_id);
        if (receipts) prime_native_need_receipt(control, parallel, "Coordinator", thunk_id);
        return false;
    }
    if (!prime_native_need_scalar_share_admitted(space, current.origin)) {
        /* Keep the canonical coordinator continuation for unqualified
         * producers. It retains all branches and their selected worlds. */
        if (!prime_eval_stack_schedule_call(space, arena, ref, NULL, fuel, true, -1,
                g_prime_need_logical_env, g_prime_need_logical_env,
                g_prime_need_evaluator_id, target))
            eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
        if (receipts) prime_native_need_receipt(control, parallel, "Suspended", thunk_id);
        control->need_pending = true;
        return true;
    }
    /* Every worker force, including a force inside an equation-tagged task,
     * shares one thunk or waits. Incomparable snapshots are not merged.
     * Sibling equation tasks are not themselves this force. */
    return prime_native_need_share_barrier_kernel(
        control, parallel, thunk_id, &current, receipts, traced);
}

static bool prime_native_parallel_ignore(Arena *arena, Atom *value,
        const Outcome *occurrence, void *context) {
    const Bindings *environment = &occurrence->env;
    (void)arena; (void)value; (void)environment; (void)context;
    return true;
}

/* This is the force operation itself, selected with its enclosing scope.
 * The plain protocol has neither receipt callbacks nor environment probes. */
CETTA_OPERATION_VARIANT(bool, return, prime_native_parallel_force_barrier, plain,
    (Space *space, Arena *arena, Atom *ref, uint64_t thunk_id, int fuel, OutcomeSet *target),
    (space, arena, ref, thunk_id, fuel, target), false, false)
CETTA_OPERATION_VARIANT(bool, return, prime_native_parallel_force_barrier, receipts,
    (Space *space, Arena *arena, Atom *ref, uint64_t thunk_id, int fuel, OutcomeSet *target),
    (space, arena, ref, thunk_id, fuel, target), true, false)
CETTA_OPERATION_VARIANT(bool, return, prime_native_parallel_force_barrier, traced,
    (Space *space, Arena *arena, Atom *ref, uint64_t thunk_id, int fuel, OutcomeSet *target),
    (space, arena, ref, thunk_id, fuel, target), false, true)
CETTA_OPERATION_VARIANT(bool, return, prime_native_parallel_force_barrier, receipts_traced,
    (Space *space, Arena *arena, Atom *ref, uint64_t thunk_id, int fuel, OutcomeSet *target),
    (space, arena, ref, thunk_id, fuel, target), true, true)
CETTA_OPERATION_ENTRY(bool, return, prime_native_parallel_force_barrier,
    (Space *space, Arena *arena, Atom *ref, uint64_t thunk_id, int fuel, OutcomeSet *target),
    (space, arena, ref, thunk_id, fuel, target))

static inline __attribute__((always_inline)) bool prime_native_parallel_effect_barrier_kernel(
    PrimeNativeControl *control, Space *s, Arena *a, Atom *atom, Atom *etype,
    int fuel, bool preserve_bindings, bool dispatch_head_ready, int strict_ready_argument,
    BindingsBuilder *environment_builder, OutcomeSet *os, bool receipts) {
    if ((control->pure_authority || control->active_scoring ||
         g_prime_eval_stack_driver->pure_authority) &&
        !prime_native_actual_call_allowed(s, a, atom)) {
        control->failed = true;
        return true;
    }
    bool private_read_service=prime_native_parallel_read_service_admitted(
        control,s,a,atom,os);
    if (!control->worker_execution && !private_read_service &&
        !prime_native_parallel_pin_effect(control->parallel_owner)) {
        eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
        return true;
    }
    if (control->worker_execution) {
        /* The same owned call returns on the coordinator. No effect has
         * executed, and its target, branch world and path fuel survive. */
        int retained_ready_argument = !dispatch_head_ready &&
            strict_ready_argument == PRIME_EVAL_STACK_READY_HEAD
                ? -1 : strict_ready_argument;
        const Bindings *environment = bindings_builder_bindings(environment_builder);
        bool retained = prime_eval_stack_schedule_call(s, a, atom, etype,
            fuel, preserve_bindings, retained_ready_argument, environment,
            environment, g_prime_need_evaluator_id, os);
        if (!retained) {
            eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
            return true;
        }
        if (private_read_service) {
            control->parallel_owner->coordinator_private=true;
            control->parallel_owner->coordinator_only=true;
        }
        if (receipts) prime_native_effect_receipt(control, "Suspended", atom);
        control->effect_pending = true;
        control->pending_effect = atom;
        return true;
    }
    if (private_read_service) {
        control->parallel_owner->coordinator_private=true;
        control->parallel_owner->coordinator_only=true;
    }
    if (receipts && control->parallel_owner) prime_native_effect_receipt(control, "Coordinator", atom);
    return false;
}

CETTA_OPERATION_VARIANT(bool, return, prime_native_parallel_effect_barrier, plain,
    (PrimeNativeControl *control, Space *s, Arena *a, Atom *atom, Atom *etype,
     int fuel, bool preserve_bindings, bool dispatch_head_ready, int strict_ready_argument,
     BindingsBuilder *environment_builder, OutcomeSet *os),
    (control, s, a, atom, etype, fuel, preserve_bindings, dispatch_head_ready,
     strict_ready_argument, environment_builder, os), false)
CETTA_OPERATION_VARIANT(bool, return, prime_native_parallel_effect_barrier, receipts,
    (PrimeNativeControl *control, Space *s, Arena *a, Atom *atom, Atom *etype,
     int fuel, bool preserve_bindings, bool dispatch_head_ready, int strict_ready_argument,
     BindingsBuilder *environment_builder, OutcomeSet *os),
    (control, s, a, atom, etype, fuel, preserve_bindings, dispatch_head_ready,
     strict_ready_argument, environment_builder, os), true)
CETTA_OPERATION_ENTRY(bool, return, prime_native_parallel_effect_barrier,
    (PrimeNativeControl *control, Space *s, Arena *a, Atom *atom, Atom *etype,
     int fuel, bool preserve_bindings, bool dispatch_head_ready, int strict_ready_argument,
     BindingsBuilder *environment_builder, OutcomeSet *os),
    (control, s, a, atom, etype, fuel, preserve_bindings, dispatch_head_ready,
     strict_ready_argument, environment_builder, os))

static uint64_t prime_native_monotonic_ns(void) {
    struct timespec time;
    if (clock_gettime(CLOCK_MONOTONIC, &time) != 0) return 0u;
    return (uint64_t)time.tv_sec * UINT64_C(1000000000) + (uint64_t)time.tv_nsec;
}

static inline __attribute__((always_inline)) bool prime_native_resource_match_task_kernel(
        CettaParallelWorker *worker, PrimeNativeParallel *parallel,
        PrimeNativeParallelRun *run, bool receipts) {
    parallel->attempted=true;parallel->worker=cetta_parallel_worker_index(worker);
    if(receipts) {
        parallel->started_ns=prime_native_monotonic_ns();
        uint32_t active=atomic_fetch_add_explicit(&run->active,1u,memory_order_acq_rel)+1u;
        uint32_t previous=atomic_load_explicit(&run->overlap,memory_order_relaxed);
        while(active>previous && !atomic_compare_exchange_weak_explicit(
            &run->overlap,&previous,active,memory_order_relaxed,memory_order_relaxed)) {}
    }
    CettaLibraryContext *library=g_library_context;
    EvalContextState previous_context=eval_context_capture();
    eval_swap_library_context(run->library);eval_context_restore(&parallel->context);
    CettaNativeCostScope *containing=cetta_native_cost_detach_begin(),cost;
    if(parallel->metered) {
        cetta_native_cost_scope_enter(&cost,&parallel->slice_cost,parallel->occurrence);
        cetta_native_cost_charge_observed(CETTA_COST_QUANTUM,1u);
    }
    parallel->spent=cetta_space_agenda_match_run(parallel->resource_match,
        CETTA_SPACE_AGENDA_MATCH_NODES)?1u:0u;
    if(parallel->metered)cetta_native_cost_scope_leave(&cost);
    cetta_native_cost_detach_end(containing);
    eval_swap_library_context(library);eval_context_restore(&previous_context);
    if(receipts) {
        parallel->finished_ns=prime_native_monotonic_ns();
        atomic_fetch_sub_explicit(&run->active,1u,memory_order_acq_rel);
    }
    return parallel->spent==1u;
}


static inline void prime_native_restore_imports(const CettaImportAlias **previous) {
    g_cetta_import_aliases = *previous;
}

static inline __attribute__((always_inline)) bool prime_native_parallel_task_kernel(
    CettaParallelWorker *worker, void *raw, void *context, bool receipts) {
    PrimeNativeParallel *parallel = raw;
    PrimeNativeParallelRun *run = context;
    __attribute__((cleanup(prime_native_restore_imports)))
    const CettaImportAlias *previous_imports = g_cetta_import_aliases;
    g_cetta_import_aliases = run->import_aliases;
    if(parallel->resource_provider)
        return prime_native_resource_match_task_kernel(worker,parallel,run,receipts);
    if (parallel->execution.profile != PRIME_NATIVE_EXECUTION_NONE)
        return prime_native_execution_task_kernel(worker, parallel, run, receipts);
    PrimeNativeControl *child = parallel->child;
    if(parallel->borrowed_source.root.space &&
        !prime_native_parallel_borrowed_current(parallel,run->library)) {
        parallel->attempted=true;parallel->spent=0u;child->invalidated=true;return false;
    }
    PrimeNativeParallel *previous_parallel = g_prime_native_parallel_current;
    g_prime_native_parallel_current = parallel;
    bool resource_execution = run->coordinator && parallel->coordinator_only &&
        !parallel->coordinator_private;
    parallel->worker = cetta_parallel_worker_index(worker);
    parallel->attempted = true;
    if (receipts) {
        parallel->started_ns = prime_native_monotonic_ns();
        uint32_t active = atomic_fetch_add_explicit(&run->active, 1u, memory_order_acq_rel) + 1u;
        uint32_t previous = atomic_load_explicit(&run->overlap, memory_order_relaxed);
        while (active > previous && !atomic_compare_exchange_weak_explicit(
            &run->overlap, &previous, active, memory_order_relaxed, memory_order_relaxed)) {}
    }
    Registry *registry = g_registry;
    Space *root = g_eval_root_space;
    CettaLibraryContext *library = g_library_context;
    EvalContextState previous_context = eval_context_capture();
    HashConsTable *hashcons = g_hashcons;
    CettaEvalEpisode *tracker = g_eval_completion_tracker;
    VariantBank *variants = g_owned_outcome_variant_bank;
    TempSpaceSet temporary = g_made_spaces, listed = g_listed_spaces, created = g_new_space_track;
    const PettaProgramRevisionProjection *projection = g_petta_program_revision_projection;
    Arena *persistent = g_eval_fallback_universe.persistent_arena;
    if (!resource_execution) {
        g_made_spaces = parallel->temporary_spaces;
        g_listed_spaces = parallel->listed_spaces;
        g_new_space_track = parallel->created_spaces;
        parallel->temporary_spaces = (TempSpaceSet){0};
        parallel->listed_spaces = (TempSpaceSet){0};
        parallel->created_spaces = (TempSpaceSet){0};
    }
    g_owned_outcome_variant_bank = &parallel->variants;
    CettaEvalEpisode completion = {.completion = CETTA_EVAL_COMPLETE};
    _Atomic bool *cancel = eval_set_cancel_token(&run->cancelled);
    EvalTermUniverseScope universe = {0};
    eval_term_universe_scope_enter(&universe, resource_execution
        ? parallel->resource_universe : &parallel->world.storage->term_universe);
    g_registry = resource_execution ? registry : &parallel->world.registry;
    g_eval_root_space = resource_execution ? root : parallel->world.space;
    if (parallel->world.storage)
        g_hashcons = NULL;
    g_eval_completion_tracker = &completion;
    eval_swap_library_context(run->library);
    eval_context_restore(&parallel->context);
    term_universe_set_persistent_arena(&g_eval_fallback_universe, resource_execution
        ? parallel->resource_owner : &parallel->world.storage->persistent_arena);
    g_petta_program_revision_projection = parallel->world.program_projection.view
        ? &parallel->world.program_projection : NULL;
    CettaNativeCostScope *containing_cost = cetta_native_cost_detach_begin();
    CettaNativeCostScope cost;
    bool metered = parallel->metered;
    if (metered) cetta_native_cost_scope_enter(&cost, &parallel->slice_cost, parallel->occurrence);
    child->worker_execution = !run->coordinator;
    uint64_t before = child->steps;
    if (run->descendants) {
        /* No parent publication or interpreter transition runs concurrently
         * with this issued child frontier. The ordinary wave owns each
         * descendant interval and joins it before this service scope exits. */
        assert(run->coordinator && !cetta_parallel_worker_active() &&
            !cetta_shared_transition_guard_held_by_current_thread() && !metered);
        PrimeNativeRunGuard guard;
        prime_native_run_enter(child,&guard);
        uint32_t workers=child->policy.workers;
        uint64_t quantum=child->policy.worker_quantum;
        child->policy.workers=run->descendant_workers;
        child->policy.worker_quantum=run->descendant_quantum;
        if(parallel->descendant_pending)child->driver.capacity_blocked=false;
        uint64_t spent=0u;
        bool waved=prime_native_control_parallel_wave(child,parallel->grant,&spent);
        if(!waved || (!spent && !child->parallel_wave_pending))parallel->descendant_refused=true;
        assert(spent<=parallel->grant);
        child->steps+=spent;
        parallel->descendant_pending=child->parallel_wave_pending;
        child->policy.workers=workers;child->policy.worker_quantum=quantum;
        if(child->driver.capacity_blocked)child->completion=CETTA_EVAL_INCOMPLETE_CAPACITY;
        prime_native_run_leave(&guard);
        parallel->spent=child->steps-before;
        parallel->completed=prime_native_control_closed(child);
    } else if (parallel->dialect_operation) {
        PrimeNativeRunGuard guard;
        prime_native_run_enter(child, &guard);
        __attribute__((cleanup(prime_eval_authority_leave)))
        PrimeEvalAuthorityGuard authority = prime_eval_authority_enter(
            child->pure_authority || parallel->dialect_operation->scoring ||
            native_dialect_work_pure(parallel->dialect_operation->dialect));
        child->active_occurrence = parallel->occurrence;
        child->active_scoring = parallel->dialect_operation->scoring;
        native_dialect_parallel_operation(parallel->dialect_operation);
        if (metered)
            cetta_native_cost_charge_observed(CETTA_COST_QUANTUM, 1u);
        child->steps++;
        child->active_occurrence = 0u;
        child->active_scoring = false;
        prime_native_run_leave(&guard);
        parallel->spent = 1u;
        parallel->completed = false;
    } else if (child->driver.capsule_stack) {
        prime_ordinary_capsule_stack_run(child,parallel->grant);
        parallel->spent=child->steps-before;
        parallel->completed=prime_native_control_closed(child);
    } else {
        prime_native_control_run(child, parallel->grant, prime_native_parallel_ignore, NULL);
        parallel->spent = child->steps - before;
        parallel->completed = prime_native_control_closed(child);
    }
    prime_native_need_claim_abandon(child);
    if (child->effect_pending) parallel->coordinator_only = true;
    if (metered) cetta_native_cost_scope_leave(&cost);
    cetta_native_cost_detach_end(containing_cost);
    if (!resource_execution) {
        if (!(hyperpose_adopt_space_set(&parallel->world, &g_made_spaces) &&
              hyperpose_adopt_space_set(&parallel->world, &g_listed_spaces) &&
              hyperpose_adopt_space_set(&parallel->world, &g_new_space_track)))
            child->driver.capacity_blocked = true;
        parallel->temporary_spaces = g_made_spaces;
        parallel->listed_spaces = g_listed_spaces;
        parallel->created_spaces = g_new_space_track;
        g_made_spaces = temporary;
        g_listed_spaces = listed;
        g_new_space_track = created;
    }
    g_owned_outcome_variant_bank = variants;
    g_petta_program_revision_projection = projection;
    term_universe_set_persistent_arena(&g_eval_fallback_universe, persistent);
    eval_swap_library_context(library);
    eval_context_restore(&previous_context);
    g_registry = registry;
    g_eval_root_space = root;
    g_hashcons = hashcons;
    g_eval_completion_tracker = tracker;
    eval_set_cancel_token(cancel);
    eval_term_universe_scope_leave(&universe);
    g_prime_native_parallel_current = previous_parallel;
    if (receipts) {
        parallel->finished_ns = prime_native_monotonic_ns();
        atomic_fetch_sub_explicit(&run->active, 1u, memory_order_acq_rel);
    }
    return true;
}

/* The diary scope belongs only to a recorded worker entry. Keeping it
 * outside the common worker also prevents a plain cleanup branch surviving
 * optimization of a zero-initialized guard. */
static inline __attribute__((always_inline)) bool prime_native_parallel_recorded_task_kernel(
    CettaParallelWorker *worker, void *raw, void *context, bool receipts) {
#if CETTA_BUILD_WITH_PRIME_CAUSAL_RECEIPTS
    PrimeNativeParallel *parallel = raw;
    __attribute__((cleanup(prime_native_history_scope_leave)))
    PrimeNeedRecordingScope history_scope = {0};
    if (parallel->history_enabled)
        prime_need_recording_enter(&history_scope, &parallel->history);
#endif
    return prime_native_parallel_task_kernel(worker, raw, context, receipts);
}

/* Select the actual worker operation once for an issued episode. The plain
 * specialization omits receipt timing, overlap accounting and diary scopes. */
CETTA_OPERATION_VARIANT(bool, return, prime_native_parallel_task, plain,
    (CettaParallelWorker *worker, void *raw, void *context),
    (worker, raw, context), false)
CETTA_OPERATION_VARIANT(bool, return, prime_native_parallel_task, receipts,
    (CettaParallelWorker *worker, void *raw, void *context),
    (worker, raw, context), true)
CETTA_OPERATION_VARIANT(bool, return, prime_native_parallel_recorded_task, plain,
    (CettaParallelWorker *worker, void *raw, void *context),
    (worker, raw, context), false)
CETTA_OPERATION_VARIANT(bool, return, prime_native_parallel_recorded_task, receipts,
    (CettaParallelWorker *worker, void *raw, void *context),
    (worker, raw, context), true)

static bool prime_native_parallel_history_requested(const PrimeNativeControl *owner) {
#if CETTA_BUILD_WITH_PRIME_CAUSAL_RECEIPTS
    return owner->history.spec.enabled || g_prime_need_recording_scope != NULL;
#else
    (void)owner;
    return false;
#endif
}

static CettaParallelTaskFn prime_native_parallel_task_select(const PrimeNativeControl *owner) {
    if (prime_native_parallel_history_requested(owner))
        return owner->policy.receipts ? prime_native_parallel_recorded_task_receipts
                                      : prime_native_parallel_recorded_task_plain;
    return owner->policy.receipts ? prime_native_parallel_task_receipts
                                  : prime_native_parallel_task_plain;
}

static void prime_native_parallel_enter(CettaParallelWorker *worker, void *context) {
    (void)worker; (void)context;
    cetta_shared_transition_scope_enter();
}
static void prime_native_parallel_leave(CettaParallelWorker *worker, void *context) {
    (void)worker; (void)context;
    eval_cleanup_owned_new_spaces_for_current_thread();
    eval_match_decision_cache_free_for_current_thread();
    eval_profiled_type_cache_free_for_current_thread();
    space_execution_analysis_cache_free_for_current_thread();
    bindings_thread_cache_free();
    cetta_shared_transition_scope_leave();
}

static bool prime_native_parallel_validate(PrimeNativeControl *owner,
                                           PrimeNativeParallel *parallel) {
    if (!space_read_token_is_current(owner->source_read)) return false;
    if(parallel->borrowed_source.root.space &&
        !prime_native_parallel_borrowed_current(parallel,g_library_context))return false;
    if (!prime_native_control_query_reads_current(owner) ||
        !prime_native_control_query_reads_current(parallel->child)) return false;
    Registry *consulted = &parallel->child->registry_read.consulted;
    for (uint32_t i = 0u; i < consulted->len; i++) {
        RegistryEntry entry = consulted->entries[i];
        if (entry.key != SYMBOL_ID_NONE) (void)registry_lookup_id(g_registry, entry.key);
        else (void)registry_lookup_name(g_registry,
            (Atom *)registry_entry_name_key(consulted, i));
    }
    return !owner->registry_read.stale && !owner->registry_read.incomplete;
}

/* The worker's combined pure flag says only that some boundary refused; it
 * cannot identify the owner. Re-evaluate the retained call over the current
 * coordinator graph. An admitted graph means the refusal is owned by the
 * worker task itself; a refusal marks every live denying parent through the
 * common graph walk. Ambiguous/missing provenance is never downgraded. */
static bool prime_native_parallel_current_authority_refused(
        PrimeNativeControl *owner,PrimeNativeWork *work,bool *classified) {
    PrimeNativeParallel *parallel=work ? work->parallel : NULL;
    *classified=false;
    if(!owner || !parallel || !parallel->authority_refusal_recorded ||
        parallel->authority_refusal_ambiguous ||
        !parallel->authority_refusal_space ||
        !parallel->authority_refusal_arena ||
        !parallel->authority_refusal_call) return false;
    Space *space=parallel->authority_refusal_space;
    if(space==parallel->world.space && work->task.space)
        space=work->task.space;
    PrimeEvalScopeWalkResult walk=PRIME_EVAL_SCOPE_WALK_CAPACITY;
    bool admitted=prime_eval_collect_call_authority_refusals_from(&owner->driver,space,
        parallel->authority_refusal_arena,parallel->authority_refusal_call,
        &walk);
    if(walk!=PRIME_EVAL_SCOPE_WALK_COMPLETE) return false;
    *classified=true;
    return !admitted;
}

static inline __attribute__((always_inline)) bool prime_native_parallel_publish_kernel(
        PrimeNativeControl *owner, PrimeNativeWork *work,
        bool receipts, bool carried) {
    PrimeNativeParallel *parallel = work->parallel;
    OutcomeSet *target = work->dialect ? native_dialect_work_target(work->dialect)
        : work->task.target;
    bool preserve_bindings = work->dialect || work->task.preserve_bindings;
    if (receipts) {
        for (; parallel->need_barriers_forwarded < parallel->child->need_barrier_count;
             parallel->need_barriers_forwarded++) {
            owner->need_barriers = cetta_realloc(owner->need_barriers,
                (owner->need_barrier_count + 1u) * sizeof(*owner->need_barriers));
            owner->need_barriers[owner->need_barrier_count++] = atom_deep_copy(
                owner->driver.arena, parallel->child->need_barriers[parallel->need_barriers_forwarded]);
        }
        for (; parallel->barriers_forwarded < parallel->child->effect_barrier_count;
             parallel->barriers_forwarded++) {
            owner->effect_barriers = cetta_realloc(owner->effect_barriers,
                (owner->effect_barrier_count + 1u) * sizeof(*owner->effect_barriers));
            owner->effect_barriers[owner->effect_barrier_count++] = atom_deep_copy(
                owner->driver.arena, parallel->child->effect_barriers[parallel->barriers_forwarded]);
        }
    } else if (carried) {
        /* Stopping omits this interval; a later recording must not publish
         * these old child receipts as though they occurred in its suffix. */
        parallel->need_barriers_forwarded = parallel->child->need_barrier_count;
        parallel->barriers_forwarded = parallel->child->effect_barrier_count;
    }
    if (!prime_native_parallel_validate(owner, parallel)) {
        owner->invalidated = true;
        return false;
    }
    if (parallel->child->failed || parallel->child->invalidated ||
        parallel->child->registry_read.incomplete) {
        bool classified=false;
        bool external_refusal=parallel->child->failed &&
            parallel->child->completion==CETTA_EVAL_INCOMPLETE_EFFECT_DENIED &&
            prime_native_parallel_current_authority_refused(owner,work,&classified);
        owner->completion = classified
            ? (external_refusal ? CETTA_EVAL_INCOMPLETE_EFFECT_DENIED
                                : CETTA_EVAL_COMPLETE)
            : parallel->child->completion;
        if (owner->completion != CETTA_EVAL_COMPLETE)
            eval_mark_incomplete(owner->completion);
        owner->failed = true;
        return false;
    }
    /* Ordinary source borrowing also retains the library service context.
     * Only that context's exact checker space has a known external owner.
     * Keep every read token; unrelated dependencies remain pending refusals. */
    if (parallel->borrowed_source.root.space &&
        (parallel->child->query_watch_linked || parallel->child->query_read_count)) {
        pthread_mutex_lock(&g_prime_query_watch_mutex);
        bool borrowed_ok = true;
        for (size_t i=0u;i<parallel->child->query_read_count;i++)
            if (!prime_native_parallel_borrowed_query_current(
                    parallel,parallel->child->query_reads[i])) {
                borrowed_ok = false;
                break;
            }
        pthread_mutex_unlock(&g_prime_query_watch_mutex);
        if (!borrowed_ok) {
            owner->driver.capacity_blocked=true;return false;
        }
    }
    bool child_has_reads = false;
    if (parallel->child->query_watch_linked) {
        pthread_mutex_lock(&g_prime_query_watch_mutex);
        child_has_reads = parallel->child->query_read_count > 0u;
        pthread_mutex_unlock(&g_prime_query_watch_mutex);
    } else {
        child_has_reads = parallel->child->query_read_count > 0u;
    }
    if (child_has_reads) {
        /* Owned executor resources need the child retained with the token.
         * The borrowed checker instead lives in the enclosing library owner. */
        if (!parallel->borrowed_source.root.space &&
            !arena_retain_owner_with_storage(owner->driver.arena,parallel,
                prime_native_parallel_retain,prime_native_parallel_release,
                prime_native_parallel_owner_storage)) {
            owner->driver.capacity_blocked=true;return false;
        }
        if (!prime_native_control_forward_query_reads(owner, parallel->child))
            return false;
    }
    while (parallel->forwarded < parallel->child->published) {
        Outcome *item = &parallel->child->output.items[parallel->forwarded];
        CettaMatchCompletion inflated =
            outcome_inflate_answer_ref(parallel->child->driver.arena, item);
        if (inflated == CETTA_MATCH_REFUTED) {
            /* An answer that contradicts its own environment is none. */
            parallel->forwarded++;
            continue;
        }
        if (inflated != CETTA_MATCH_MATCHED) {
            owner->driver.capacity_blocked = true;
            return false;
        }
#ifndef CETTA_PRIME_NATIVE_CONTROL_MUTATION_UNPREPARED_PARALLEL_RETURN
        if (!prime_native_return_prepare_target(target)) {
            owner->driver.capacity_blocked = true;
            return false;
        }
#endif
        CettaCount before = target->len;
        if (!outcome_set_add_promoted_existing(owner->driver.arena,
                target, item, preserve_bindings)) {
            owner->driver.capacity_blocked = true;
            return false;
        }
        /* An ordinary outcome promotion shares the enclosing Need episode.
         * A detached episode instead transfers its complete world before
         * the private owner may be retired. */
        Outcome *promoted = &target->items[before];
        Arena *receiving=outcome_set_payload_arena(target,owner->driver.arena);
        if (!bindings_promote_atoms_to_arena(&promoted->env,receiving) ||
            (parallel->borrowed_source.root.space &&
             !prime_ordinary_received_outcome(receiving,promoted))) {
            outcome_free_fields(promoted);
            target->len = before;
            owner->driver.capacity_blocked = true;
            return false;
        }
#ifndef CETTA_PRIME_NATIVE_CONTROL_MUTATION_UNPREPARED_PARALLEL_RETURN
        prime_native_return_commit_target(target);
#endif
        /* This row is committed before waking its receiver. A later
         * refusal cannot move it back behind the producer's cursor. */
        parallel->forwarded++;
        if (!prime_eval_stack_stream_note(target))
            return false;
    }
    return prime_eval_stack_stream_note(target);
}

CETTA_OPERATION_VARIANT(bool, return, prime_native_parallel_publish, plain,
    (PrimeNativeControl *owner, PrimeNativeWork *work), (owner, work), false, false)
CETTA_OPERATION_VARIANT(bool, return, prime_native_parallel_publish, carried,
    (PrimeNativeControl *owner, PrimeNativeWork *work), (owner, work), false, true)
CETTA_OPERATION_VARIANT(bool, return, prime_native_parallel_publish, receipts,
    (PrimeNativeControl *owner, PrimeNativeWork *work), (owner, work), true, false)
CETTA_OPERATION_ENTRY(bool, return, prime_native_parallel_publish,
    (PrimeNativeControl *owner, PrimeNativeWork *work), (owner, work))

/* Controller ownership selects its actual operations at run boundaries. */
static void prime_native_parallel_operations_select(void) {
    const PrimeNativeControl *control = g_prime_eval_stack_driver
        ? g_prime_eval_stack_driver->control : NULL;
    bool receipts = control && control->policy.receipts;
    bool carried = control && control->receipts_started;
    bool traced = prime_native_control_trace_enabled() != 0;
    static _Thread_local int selected_diagnostics = -1;
    static _Thread_local bool selected_receipts;
    static _Thread_local bool selected_carried;
    if (selected_diagnostics == (int)traced && selected_receipts == receipts &&
        selected_carried == carried) return;
    selected_diagnostics = traced;
    selected_receipts = receipts;
    selected_carried = carried;
    eval_apply_space_mutation_selected = traced
        ? eval_apply_space_mutation_traced : eval_apply_space_mutation_plain;
    prime_weight_exact_rational_selected = traced
        ? prime_weight_exact_rational_traced : prime_weight_exact_rational_plain;
    prime_native_parallel_publish_selected = receipts
        ? prime_native_parallel_publish_receipts
        : (carried ? prime_native_parallel_publish_carried
                   : prime_native_parallel_publish_plain);
    prime_native_parallel_effect_barrier_selected = receipts
        ? prime_native_parallel_effect_barrier_receipts
        : prime_native_parallel_effect_barrier_plain;
    prime_native_parallel_force_barrier_selected = receipts
        ? (traced ? prime_native_parallel_force_barrier_receipts_traced
                  : prime_native_parallel_force_barrier_receipts)
        : (traced ? prime_native_parallel_force_barrier_traced
                  : prime_native_parallel_force_barrier_plain);
}

/* Read dependencies are part of the paid packet's publication authority.
 * Moving application to parent selection must not discard empty query reads. */
static bool prime_native_parallel_apply_ready(PrimeNativeControl *owner,PrimeNativeWork *work) {
    return !work->parallel || !work->prepared_publication ||
        prime_native_parallel_publish(owner,work);
}

#if CETTA_BUILD_WITH_PRIME_CAUSAL_RECEIPTS
/* Nested workers do not own the enclosing history spec. Record into a
 * same-group slice, then publish its frames onto the enclosing selection
 * after the join. A refused reservation leaves this slice unrecorded and
 * does not mark the parent slice incomplete. */
static void prime_native_parallel_history_inherit(PrimeNativeParallel *parallel) {
    if (parallel->history.recording &&
        prime_need_recording_readable(&parallel->history))
        return;
    parallel->history = (PrimeNeedReceipt){0};
    if (!prime_need_recording_inherit(&parallel->history)) {
        parallel->history_enabled = false;
        parallel->history = (PrimeNeedReceipt){0};
    }
}

static void prime_native_parallel_history_publish(PrimeNativeParallel *parallel) {
    if (parallel)
        prime_need_recording_publish(&parallel->history);
}
#endif

static void prime_native_parallel_slice_begin(PrimeNativeControl *owner,
        PrimeNativeParallel *parallel, uint64_t grant, uint64_t occurrence) {
    if (owner->event_cost.compact && parallel->child)
        parallel->child->policy.cost_compact = true;
#if CETTA_BUILD_WITH_PRIME_CAUSAL_RECEIPTS
    parallel->history_enabled = owner->history.spec.enabled ||
        g_prime_need_recording_scope != NULL;
    if (owner->history.spec.enabled)
        parallel->history = prime_native_history_reserve(owner);
    else if (parallel->history_enabled)
        prime_native_parallel_history_inherit(parallel);
    else
        parallel->history = (PrimeNeedReceipt){0};
    if (owner->history.active && owner->history.active->occurrence == occurrence) {
        owner->history.active->prepared = parallel->history;
        owner->history.active->preparation = true;
    }
#endif
    cetta_native_cost_free(&parallel->slice_cost);
    /* An inner agenda may have no public meter of its own while executing
     * inside an enclosing observation. Its physical worker slice still
     * belongs to that observation, with the original event identities. */
    parallel->metered = cetta_native_cost_account_scope() != NULL;
    if (parallel->metered) {
        if (!cetta_native_cost_active())
            cetta_native_cost_init_equations(&parallel->slice_cost);
        else if (cetta_native_cost_events_requested())
            cetta_native_cost_init(&parallel->slice_cost);
        else
            cetta_native_cost_init_compact(&parallel->slice_cost);
        if (cetta_native_cost_equations_requested()) {
            bool enabled = cetta_native_cost_enable_equations(&parallel->slice_cost);
            assert(enabled); (void)enabled;
        }
    }
    if (parallel->child && parallel->execution.profile == PRIME_NATIVE_EXECUTION_NONE) {
        parallel->child->policy.receipts = owner->policy.receipts;
        if (owner->policy.receipts) parallel->child->receipts_started = true;
    }
    parallel->grant = grant;
    parallel->spent = 0u;
    parallel->occurrence = occurrence;
    parallel->attempted = false;
    parallel->completed = false;
    parallel->phase = 0u;
}

static bool prime_native_parallel_recover(PrimeNativeControl *owner) {
    if (owner->parallel_wave_pending) return true;
    for (size_t i = 0u; i < owner->parallel_inflight_count; i++) {
        CettaOwnedContinuation *owned = &owner->parallel_inflight[i];
        if (!owned->payload) continue;
        if (!owned->resume_lease) {
            /* Borrowed entries remain in their original parent frontier.
             * A revision withdraws only future preparation, not paid state. */
            PrimeNativeWork *work=owned->payload;
            if (work->parallel) {
                if (work->parallel->attempted) work->prepared_publication=true;
                work->parallel->dialect_operation=NULL;
            }
            continue;
        }
        if (owned->payload && !cetta_continuation_hub_requeue(&owner->hub, owned)) {
            owner->driver.capacity_blocked = true;
            return false;
        }
    }
    free(owner->parallel_inflight);
    owner->parallel_inflight = NULL;
    owner->parallel_inflight_count = 0u;
    return true;
}

/* An explicit controller or consumer revision withdraws the old wave grant,
 * retaining each occurrence's exact child world and unpublished returns.
 * Allowance-only resumption never takes this path. */
static bool prime_native_parallel_interrupt_wave(PrimeNativeControl *owner) {
    owner->parallel_wave_pending = false;
    owner->parallel_wave_cursor = 0u;
    return prime_native_parallel_recover(owner);
}

static bool prime_native_parallel_join_owned(PrimeNativeControl *owner,
                                             CettaOwnedContinuation *owned) {
    PrimeNativeWork *work = owned->payload;
    PrimeNativeParallel *parallel = work->parallel;
    assert(!parallel->resource_provider);
    bool completed = parallel->completed;
    bool park = !completed && prime_native_control_waiting_verdict(parallel->child);
    /* Requeue before publication can introduce new producers. The payload's
     * original occurrence identity and its return obligation remain live. */
    if (!completed && !park && !cetta_continuation_hub_requeue(&owner->hub, owned)) {
        owner->driver.capacity_blocked = true;
        return false;
    }
    bool published = prime_native_parallel_publish(owner, work);
    if (published) work->prepared_publication=false;
    if (park && published) {
        size_t count = owner->parked_count;
        if (count == SIZE_MAX / sizeof(*owner->parked)) {
            owner->driver.capacity_blocked = true;
            return false;
        }
        if(!prime_need_force_service_reserve(owner,1u)) {
            owner->driver.capacity_blocked=true;return false;
        }
        owner->parked[count] = *owned;
        owner->parked_count++;
        *owned = (CettaOwnedContinuation){0};
        return true;
    }
    if (completed && published) {
        PrimeEvalStackFrame *parent = work->parent;
        if (parent) {
            assert(parent->control_pending > 0u);
            parent->control_pending--;
            prime_native_control_notify_closed(owner, parent);
        }
        bool released = cetta_continuation_hub_release_lease(&owner->hub, owned);
        assert(released);
        cetta_owned_continuation_destroy(owned);
    } else if (completed) {
        if (!cetta_continuation_hub_requeue(&owner->hub, owned)) owner->driver.capacity_blocked = true;
    }
    return published;
}

/* The selected outer lease holds this complete private driver through a
 * synchronous descendant wave. Only already-issued equation alternatives
 * may be lent; return frames, Need state and source lifetime stay here. */
static uint64_t prime_native_descendant_grant(PrimeNativeControl *owner,
        const CettaOwnedContinuation *owned) {
    if (!owner || !owned || !owner->driver.ordinary_descendants ||
        !owner->driver.ordinary_ordered || owner->parallel_inflight ||
        owner->parallel_wave_pending || owner->active_allowance < 2u ||
        cetta_parallel_worker_active() || g_prime_native_parallel_current ||
        cetta_shared_transition_guard_held_by_current_thread() ||
        cetta_native_cost_account_scope() || cetta_native_cost_observer_active() ||
        owner->policy.receipts || owned->provider != &prime_native_work_provider ||
        !owned->payload || !owned->resume_lease ||
        owned->resume_store != owner->hub.store.identity ||
        owned->occurrence_id != owner->active_occurrence) return 0u;
#if CETTA_BUILD_WITH_PRIME_CAUSAL_RECEIPTS
    if (owner->history.spec.enabled || g_prime_need_recording_scope) return 0u;
#endif
    uint32_t workers=owner->policy.workers?owner->policy.workers:eval_current_num_threads();
    if (workers<2u) return 0u;
    bool leased=false;
    for(size_t i=0u;i<owner->hub.store.lease_length;i++) {
        const CettaContinuationLease *lease=&owner->hub.store.leases[i];
        if(lease->occurrence==owned->occurrence_id && lease->lease==owned->resume_lease &&
           lease->payload==owned->payload && lease->provider==owned->provider) leased=true;
    }
    if(!leased)return 0u;
    PrimeNativeWork *work=owned->payload;
    PrimeNativeParallel *parallel=work->parallel;
    if(work->owner!=owner || !work->task_initialized || work->prepared_publication ||
       work->resource_step || work->dialect || work->licence || !parallel ||
       parallel->execution.profile!=PRIME_NATIVE_EXECUTION_NONE ||
       parallel->resource_provider || parallel->coordinator_only || parallel->refill_item ||
       parallel->descendant_refused || parallel->completed || !parallel->child) return 0u;
    if(work->parent && (!prime_native_frame_index_find(owner,work->parent) ||
       work->parent->control_retired || work->parent->arena!=owner->driver.arena ||
       !work->parent->control_pending))return 0u;
    PrimeEvalStackFrame *target=work->task.target==&owner->output?NULL:
        prime_native_control_target_owner(owner,work->task.target);
    if(work->task.target!=&owner->output && (!target || target->control_retired ||
       target->arena!=owner->driver.arena))return 0u;
    if(!work->task.target || (work->task.target->payload_owner &&
       work->task.target->payload_owner!=owner->driver.arena))return 0u;
    PrimeNativeControl *child=parallel->child;
    if(child->parallel_owner!=parallel || child->driver.control!=child ||
       !child->driver.ordinary_ordered || child->failed || child->invalidated ||
       child->effect_pending || child->need_pending || child->registry_read.incomplete ||
       child->registry_read.stale || child->cost_enabled || child->policy.receipts ||
       child->refill_pending || child->query_read_count ||
       !space_read_token_is_current(owner->source_read) ||
       !space_read_token_is_current(child->source_read))return 0u;
#if CETTA_BUILD_WITH_PRIME_CAUSAL_RECEIPTS
    if(child->history.spec.enabled)return 0u;
#endif
    if(parallel->borrowed_source.root.space &&
       !prime_native_parallel_borrowed_current(parallel,g_library_context))return 0u;
    RegistryReadView registry=child->registry_read;
    if(!registry_read_view_validate(&registry,&parallel->world.registry))return 0u;
    if(parallel->descendant_pending) {
        if(!child->parallel_wave_pending)return 0u;
        return owner->active_allowance;
    }
    if(child->driver.capacity_blocked || child->parallel_wave_pending ||
       child->parallel_inflight || prime_native_control_closed(child) ||
       prime_native_control_waiting_verdict(child))return 0u;
    for(size_t i=0u;i<cetta_continuation_hub_length(&child->hub);i++) {
        const CettaOwnedContinuation *entry=cetta_continuation_hub_at(&child->hub,i);
        if(entry->provider!=&prime_native_work_provider || !entry->payload)return 0u;
    }
    PrimeNativeWork *first=prime_native_control_peek(child);
    if(!first || first->prepared_publication || !first->task_initialized || !first->parent ||
       !prime_native_frame_index_find(child,first->parent) ||
       first->parent->control_retired ||
       first->parent->kind!=PRIME_EVAL_STACK_FRAME_EQUATION_SEARCH)return 0u;
    PrimeEvalStackFrame *parent=first->parent;
    if(parent->arena!=child->driver.arena || !parent->target)return 0u;
    PrimeEvalStackFrame *receiver=parent->target==&child->output?NULL:
        prime_native_control_target_owner(child,parent->target);
    if(parent->target!=&child->output && (!receiver || receiver->control_retired ||
       receiver->arena!=child->driver.arena))return 0u;
    if(parent->target->payload_owner && parent->target->payload_owner!=child->driver.arena)return 0u;
    size_t count=0u;
    for(size_t i=0u;i<cetta_continuation_hub_length(&child->hub);i++) {
        const CettaOwnedContinuation *entry=cetta_continuation_hub_at(&child->hub,i);
        if(entry->provider!=&prime_native_work_provider || !entry->payload)return 0u;
        PrimeNativeWork *candidate=entry->payload;
        if(!candidate->task_initialized)continue;
        if(entry->resume_lease ||
           candidate->owner!=child || candidate->parent!=parent || candidate->resource_step ||
           candidate->dialect || candidate->licence ||
           !prime_native_equation_attachment(candidate))return 0u;
        count++;
    }
    if(count<2u || parent->control_pending<count)return 0u;
    size_t capacity=(size_t)workers;
    if(child->driver.ordinary_ready_queue) {
        if(capacity>SIZE_MAX/2u)return 0u;
        capacity*=2u;
    }
    if(count>capacity)count=capacity;
    uint64_t quantum=owner->policy.worker_quantum?owner->policy.worker_quantum:1u;
    uint64_t factor=child->driver.ordinary_refill?4u:1u;
    if(quantum>UINT64_MAX/factor || quantum*factor>UINT64_MAX/count)return 0u;
    uint64_t grant=quantum*factor*(uint64_t)count;
    return grant<=owner->active_allowance?grant:0u;
}

static void prime_native_parallel_single(PrimeNativeControl *owner,
                                         CettaOwnedContinuation *owned) {
    PrimeNativeWork *candidate = owned->payload;
    prime_native_need_share_release(candidate);
    if (candidate->parallel->execution.profile != PRIME_NATIVE_EXECUTION_NONE) {
        prime_native_execution_single(owner, owned);
        return;
    }
    __attribute__((cleanup(eval_shared_transition_scope_leave)))
    bool coordinator_scope = !cetta_shared_transition_scope_active();
    if (coordinator_scope) cetta_shared_transition_scope_enter();
    PrimeNativeControl *stack_child=candidate->parallel->child;
    bool needs_adoption=stack_child && stack_child->driver.capsule_stack &&
        (stack_child->driver.capsule_frontier || stack_child->need_pending ||
         stack_child->effect_pending || cetta_native_cost_account_scope() ||
         cetta_native_cost_observer_active() || owner->policy.receipts
#if CETTA_BUILD_WITH_PRIME_CAUSAL_RECEIPTS
         || owner->history.spec.enabled || g_prime_need_recording_scope
#endif
         );
    if (needs_adoption &&
        (!prime_native_parallel_validate(owner,candidate->parallel) ||
         !registry_read_view_validate(&stack_child->registry_read,
             &candidate->parallel->world.registry) ||
         !prime_ordinary_capsule_stack_adopt(stack_child))) {
        owner->active_spent=0u;
        if (!cetta_continuation_hub_requeue(&owner->hub,owned)) {
            assert(!owner->parallel_inflight);
            owner->parallel_inflight=cetta_malloc(sizeof(*owned));
            owner->parallel_inflight_count=1u;owner->parallel_inflight[0]=*owned;
            *owned=(CettaOwnedContinuation){0};
        }
        owner->driver.capacity_blocked=true;
        return;
    }
    uint64_t descendant_grant=prime_native_descendant_grant(owner,owned);
    if(candidate->parallel->descendant_pending && !descendant_grant) {
        /* An issued frontier cannot be reinterpreted as a generic guarded
         * single. Keep its paid state and lease until its exact profile can
         * resume; changed authority never licenses a fallback execution. */
        owner->active_spent=0u;
        if(!cetta_continuation_hub_requeue(&owner->hub,owned)) {
            assert(!owner->parallel_inflight);
            owner->parallel_inflight=cetta_malloc(sizeof(*owned));
            owner->parallel_inflight_count=1u;owner->parallel_inflight[0]=*owned;
            *owned=(CettaOwnedContinuation){0};
        }
        owner->driver.capacity_blocked=true;
        return;
    }
    __attribute__((cleanup(cetta_shared_transition_guard_leave)))
    CettaSharedTransitionGuard coordinator_transition={0};
    if(!descendant_grant)cetta_shared_transition_guard_enter(&coordinator_transition);
    assert(!owner->parallel_inflight);
    owner->parallel_inflight = cetta_malloc(sizeof(*owned));
    owner->parallel_inflight_count = 1u;
    owner->parallel_inflight[0] = *owned;
    *owned = (CettaOwnedContinuation){0};
    owned = &owner->parallel_inflight[0];
    PrimeNativeWork *work = owned->payload;
    owner->active_spent=0u;
    if (!work->prepared_publication) {
        PrimeNativeParallelRun run={.library=g_library_context,.coordinator=true,
            .import_aliases=g_cetta_import_aliases,
            .receipts=owner->policy.receipts,.descendants=descendant_grant!=0u,
            .descendant_workers=owner->policy.workers?owner->policy.workers:eval_current_num_threads(),
            .descendant_quantum=owner->policy.worker_quantum};
        uint64_t grant=descendant_grant?descendant_grant:1u;
        if (work->parallel->child->driver.capsule_stack) {
            uint64_t quantum=owner->policy.worker_quantum?owner->policy.worker_quantum:64u;
            grant=owner->active_allowance<quantum?owner->active_allowance:quantum;
        }
        prime_native_parallel_slice_begin(owner,work->parallel,grant,owned->occurrence_id);
        CettaParallelWorker worker={.index=0u};
        (void)prime_native_parallel_task_select(owner)(&worker,work->parallel,&run);
#if CETTA_BUILD_WITH_PRIME_CAUSAL_RECEIPTS
        if (prime_native_parallel_history_requested(owner))
            prime_native_parallel_history_publish(work->parallel);
#endif
        owner->active_spent=work->parallel->spent;
        assert(owner->active_spent<=owner->active_allowance);
        CettaNativeCostLedger *slice=&work->parallel->slice_cost;
        if(work->parallel->metered && !cetta_native_cost_join(&slice,1u))owner->failed=true;
        work->prepared_publication=true;
        if(work->parallel->child->driver.capacity_blocked)
            owner->driver.capacity_blocked=true;
    }
    (void)prime_native_parallel_join_owned(owner, owned);
    if (!owned->payload) (void)prime_native_parallel_recover(owner);
}

static int prime_native_supply_compare(const void *left, const void *right) {
    return cetta_resource_identity_compare(((const CettaResourceSupply *)left)->identity,
        ((const CettaResourceSupply *)right)->identity);
}

#include "prime_native_refill.inc"

static uint64_t prime_native_parallel_execute(PrimeNativeControl *owner,
        PrimeNativeWork **works, const CettaOwnedContinuation *owned,
        size_t count, uint32_t workers, size_t deferred) {
    uint64_t refill_spent=0u;
    if (prime_native_refill_execute(owner,works,owned,count,workers,&refill_spent))
        return refill_spent;
    bool metered = cetta_native_cost_account_scope() != NULL;
    CettaNativeCostLedger **slices = metered ? cetta_malloc(count*sizeof(*slices)) : NULL;
    PrimeNativeParallelRun run = {.library = g_library_context, .import_aliases = g_cetta_import_aliases,
                                  .receipts = owner->policy.receipts};
    CettaParallelTaskFn task = prime_native_parallel_task_select(owner);
    CettaParallelExecutor executor;
    CettaParallelExecutorConfig config = {
        .thread_count = workers, .prefer_persistent_workers = true,
        .user = &run, .task_fn = task,
        .worker_enter = prime_native_parallel_enter, .worker_leave = prime_native_parallel_leave,
        .worker_failure_message = "native worker episode",
    };
    bool initialized = cetta_parallel_executor_init(&executor,&config);
    bool queued = initialized;
    for (size_t i = 0u; i < count; i++) {
        PrimeNativeParallel *parallel = works[i]->parallel;
        if (slices) slices[i] = &parallel->slice_cost;
        if (queued) queued = cetta_parallel_executor_push(&executor,parallel);
        cetta_native_cost_charge(CETTA_COST_WORKER_DISPATCH,1u);
    }
    bool ran = queued && cetta_parallel_executor_run(&executor);
    if (initialized) cetta_parallel_executor_free(&executor);
    if (!ran) {
        /* No owned work is lost if a pool cannot run the episode. Complete
         * each still-unattempted slice through the same native driver. */
        for (size_t i = 0u; i < count; i++) if (!works[i]->parallel->attempted) {
            CettaParallelWorker worker = {.index = 0u};
            works[i]->parallel->phase = 1u;
            (void)task(&worker,works[i]->parallel,&run);
        }
    }
    for (size_t i = 0u; i < count; i++)
        prime_native_execution_joined(works[i]->parallel);
#if CETTA_BUILD_WITH_PRIME_CAUSAL_RECEIPTS
    if (prime_native_parallel_history_requested(owner))
        for (size_t i = 0u; i < count; i++)
            prime_native_parallel_history_publish(works[i]->parallel);
#endif
    uint64_t spent = 0u;
    Atom **branches = run.receipts ? cetta_malloc(count*sizeof(*branches)) : NULL;
    CettaNativeCostPlacement *placement = metered ? cetta_malloc(count*sizeof(*placement)) : NULL;
    for (size_t i = 0u; i < count; i++) {
        PrimeNativeParallel *parallel = works[i]->parallel;
        spent += parallel->spent;
        if (placement) placement[i] = (CettaNativeCostPlacement){parallel->phase, parallel->worker};
        if (!branches) continue;
        Arena *arena = owner->driver.arena;
        branches[i] = atom_expr(arena,(Atom *[]){atom_symbol(arena,"NativeBranchSlice"),
            prime_native_occurrence_atom(arena,owned[i].occurrence_id),
            parallel->metered ? prime_native_occurrence_atom(arena,parallel->slice_cost.identity)
                              : atom_symbol(arena,"Untracked"),
            parallel->metered ? prime_native_occurrence_atom(arena,parallel->slice_cost.total.work)
                              : atom_symbol(arena,"Untracked"),
            parallel->metered ? prime_native_occurrence_atom(arena,parallel->slice_cost.total.span)
                              : atom_symbol(arena,"Untracked"),
            prime_native_occurrence_atom(arena,parallel->worker),
            prime_native_occurrence_atom(arena,parallel->started_ns),
            prime_native_occurrence_atom(arena,parallel->finished_ns),
            prime_native_occurrence_atom(arena,parallel->phase)},9u);
    }
    if (metered && !cetta_native_cost_join_scheduled(slices,placement,count)) owner->failed = true;
    free(placement);
    if (branches) {
        Arena *arena = owner->driver.arena;
        Atom *receipt = atom_expr(arena,(Atom *[]){atom_symbol(arena,"NativeParallelWave"),
            prime_native_occurrence_atom(arena,atomic_load_explicit(&run.overlap,memory_order_relaxed)),
            atom_expr(arena,branches,(CettaExprLen)count),
            prime_native_occurrence_atom(arena,deferred)},4u);
        owner->parallel_waves = cetta_realloc(owner->parallel_waves,
            (owner->parallel_wave_count+1u)*sizeof(*owner->parallel_waves));
        owner->parallel_waves[owner->parallel_wave_count++] = receipt;
    }
    free(branches);
    for (size_t i=0u;i<count;i++) cetta_native_cost_charge(CETTA_COST_WORKER_JOIN,1u);
    free(slices);
    return spent;
}

/* The selected wave and its grant belong to the continuation, not the
 * observation allowance. A smaller allowance may pause a private episode,
 * but no partial return wakes the parent before that same grant ends. */
static uint64_t prime_native_parallel_resume_wave(PrimeNativeControl *owner,
                                                 uint64_t budget) {
    size_t count=owner->parallel_inflight_count;
    CettaOwnedContinuation *owned=owner->parallel_inflight;
    assert(owner->parallel_wave_pending && count);
    size_t active=0u;
    for (size_t i=0u;i<count;i++) {
        PrimeNativeWork *work=owned[i].payload;
        if (!work->parallel->wave_settled) active++;
    }
    uint64_t spent=0u;
    if (active && budget) {
        PrimeNativeWork **works=cetta_malloc(active*sizeof(*works));
        CettaOwnedContinuation *selected=cetta_malloc(active*sizeof(*selected));
        uint64_t *grants=calloc(count,sizeof(*grants));
        if (!grants) {
            free(works);free(selected);owner->driver.capacity_blocked=true;return 0u;
        }
        uint64_t share=budget/active, extra=budget%active;
        size_t last=owner->parallel_wave_cursor;
        for (size_t j=0u;j<count;j++) {
            size_t i=(owner->parallel_wave_cursor+j)%count;
            PrimeNativeParallel *parallel=((PrimeNativeWork *)owned[i].payload)->parallel;
            if (parallel->wave_settled) continue;
            uint64_t grant=share;
            if (extra) {grant++;extra--;last=(i+1u)%count;}
            if (grant>parallel->wave_remaining) grant=parallel->wave_remaining;
            grants[i]=grant;
        }
        owner->parallel_wave_cursor=last;
        size_t n=0u;
        for (size_t i=0u;i<count;i++) if (grants[i]) {
            PrimeNativeWork *work=owned[i].payload;
            prime_native_parallel_slice_begin(owner,work->parallel,grants[i],owned[i].occurrence_id);
            selected[n]=owned[i];works[n++]=work;
        }
        free(grants);
        assert(n);
        prime_native_control_accepted_progress(owner);
        spent=prime_native_parallel_execute(owner,works,selected,n,
            owner->parallel_wave_workers,owner->parallel_wave_deferred);
        for (size_t i=0u;i<n;i++) {
            PrimeNativeParallel *parallel=works[i]->parallel;
            assert(parallel->spent<=parallel->wave_remaining);
            parallel->wave_remaining-=parallel->spent;
            PrimeNativeControl *child=parallel->child;
            parallel->wave_settled=!parallel->wave_remaining || parallel->completed ||
                parallel->resource_provider || (child &&
                (child->failed || child->invalidated || child->effect_pending || child->need_pending ||
                 child->driver.capsule_frontier ||
                 prime_native_control_waiting_verdict(child)));
            if (child && parallel->execution.profile == PRIME_NATIVE_EXECUTION_NONE &&
                (child->driver.capacity_blocked || child->registry_read.incomplete))
                owner->driver.capacity_blocked=true;
            if (child && child->completion==CETTA_EVAL_INCOMPLETE_CANCELLED)
                owner->completion=child->completion;
        }
        free(works);free(selected);
    }
    /* A failed account join retains this complete wave, including paid
     * outputs and grants. Retry the account before queue publication. */
    if (owner->refill_pending) return spent;
    bool settled=true;
    for (size_t i=0u;i<count;i++)
        settled=settled && ((PrimeNativeWork *)owned[i].payload)->parallel->wave_settled;
    if (settled) {
        owner->parallel_wave_pending=false;
        /* No provider is applied here. Its full paid result remains on
         * the original occurrence until the parent agenda selects it. */
        for (size_t i=0u;i<count;i++) {
            PrimeNativeWork *work=owned[i].payload;
            if(work->parallel->attempted)work->prepared_publication=true;
        }
        prime_native_control_scan(owner);
        (void)prime_native_parallel_recover(owner);
    }
    return spent;
}

static bool prime_native_control_parallel_wave(PrimeNativeControl *owner,
                                               uint64_t budget, uint64_t *spent_out) {
    *spent_out=0u;
    if (owner->parallel_wave_pending) {
        *spent_out=prime_native_parallel_resume_wave(owner,budget);
        return true;
    }
    size_t ready = cetta_continuation_hub_length(&owner->hub);
    uint32_t workers = owner->policy.workers ? owner->policy.workers : eval_current_num_threads();
    if (workers < 2u || ready < 2u || budget == 0u ||
        cetta_parallel_worker_active() || cetta_shared_transition_guard_held_by_current_thread()) return 0u;
    if (workers > ready) workers = (uint32_t)ready;
    CettaSelectionLane lane;
    size_t first;
    CettaSelectionAutomaton selection = owner->hub.schedule;
    if (selection.state >= selection.state_count) return 0u;
    lane = (CettaSelectionLane)selection.lane[selection.state];
    if (!cetta_selection_automaton_select(&selection, ready, &first)) return 0u;
    if (lane != CETTA_SELECTION_LANE_OLDEST && owner->policy.priority)
        first = prime_native_control_priority_index(owner);
    PrimeNativeWork *first_work = cetta_continuation_hub_at(&owner->hub, first)->payload;
    if (!prime_native_parallel_prepare(owner, first_work)) return 0u;
    bool acquired_wave = first_work->parallel->execution.profile != PRIME_NATIVE_EXECUTION_NONE;
    /* Independent private continuations may wait in the existing executor
     * queue without holding a physical worker. This bounded ordinary
     * profile still joins the whole cohort before replenishing it. It does
     * not transfer a descendant frontier or share mutable Need producers. */
    bool ready_queue = owner->driver.ordinary_ordered &&
        owner->driver.ordinary_ready_queue && !acquired_wave &&
        first_work->task_initialized && !first_work->resource_step && !first_work->dialect;
    size_t preparation_limit = workers;
    if (ready_queue) {
        size_t extra = ready - preparation_limit;
        if (extra > workers) extra = workers;
        preparation_limit += extra;
    }
    if (ready > (SIZE_MAX / sizeof(CettaResourceClaim)) / 3u ||
        ready > SIZE_MAX / sizeof(CettaResourceFootprint) ||
        ready > SIZE_MAX / sizeof(size_t) || ready > SIZE_MAX / sizeof(CettaResourceSupply) - 2u)
        return 0u;
    size_t *order = cetta_malloc(ready * sizeof(*order));
    for (size_t i = 0u; i < ready; i++) order[i] = i;
    order[0] = first;
    for (size_t i = 1u; i <= first; i++) order[i] = i - 1u;
    {
        /* The physical wave is a snapshot of the declared agenda. Only
         * logical selection below commits an operation, so a new better key
         * may still precede an already prepared later occurrence. */
        CettaSelectionAutomaton projected = owner->hub.schedule;
        for (size_t i = 0u; i < ready; i++) order[i] = i;
        for (size_t at = 0u; at < ready; at++) {
            size_t selected;
            CettaSelectionLane next = (CettaSelectionLane)projected.lane[projected.state];
            bool valid = cetta_selection_automaton_select(&projected, ready-at, &selected);
            assert(valid);
            selected += at;
            if (next != CETTA_SELECTION_LANE_OLDEST && owner->policy.priority) {
                selected = at;
                for (size_t i = at+1u; i < ready; i++)
                    if (prime_native_work_key_less(owner,
                            cetta_continuation_hub_at(&owner->hub, order[i])->payload,
                            cetta_continuation_hub_at(&owner->hub, order[selected])->payload))
                        selected = i;
            }
            size_t chosen = order[selected];
            memmove(order+at+1u, order+at, (selected-at)*sizeof(*order));
            order[at] = chosen;
        }
    }
    CettaResourceSupply *supply = cetta_malloc((ready + 2u) * sizeof(*supply));
    CettaResourceClaim *claims = cetta_malloc(ready * 3u * sizeof(*claims));
    CettaResourceFootprint *footprints = calloc(ready, sizeof(*footprints));
    CettaResourceIdentity source_id = {1u, owner->source_read.instance_id, owner->source_read.revision};
    CettaResourceIdentity slots_id = {2u, (uint64_t)(uintptr_t)owner, 0u};
    supply[ready] = (CettaResourceSupply){source_id,1u};
    supply[ready + 1u] = (CettaResourceSupply){slots_id,workers};
    size_t prepared_count = 0u;
    for (size_t i = 0u; i < ready; i++) {
        const CettaOwnedContinuation *owned = cetta_continuation_hub_at(&owner->hub, order[i]);
        CettaResourceIdentity task_id = {0u,(uint64_t)(uintptr_t)owner,owned->occurrence_id};
        supply[i] = (CettaResourceSupply){task_id,1u};
        claims[3u*i] = (CettaResourceClaim){task_id,1u,0u};
        claims[3u*i+1u] = (CettaResourceClaim){source_id,0u,1u};
        claims[3u*i+2u] = (CettaResourceClaim){slots_id,1u,0u};
        /* Preparation remains bounded independently of source size. Queue
         * entries own private execution, not an occupied physical worker;
         * the executor enforces the active worker bound at dispatch. */
        PrimeNativeWork *candidate = owned->payload;
        /* Protocol stays with the occurrence: child episode, dialect
         * operation or private matcher packet. Their states are never cast
         * to one common execution mode. */
        bool acquired_candidate = !candidate->task_initialized && candidate->frame &&
            prime_native_frame_index_find(owner, candidate->frame) &&
            candidate->frame->kind == PRIME_EVAL_STACK_FRAME_CONTROL_NESTED &&
            candidate->frame->control_nested_operation;
        bool queue_candidate = !ready_queue || (candidate->task_initialized &&
            !candidate->resource_step && !candidate->dialect);
        bool prepared = prepared_count < preparation_limit && queue_candidate &&
            acquired_candidate == acquired_wave && prime_native_parallel_prepare(owner, candidate);
        if (prepared) prepared_count++;
        /* The ordinary queue checks task consumption and source reads.
         * Worker credits constrain simultaneous execution in the executor,
         * rather than the number of authenticated waiting capsules. */
        footprints[i] = (CettaResourceFootprint){claims + 3u*i,ready_queue ? 2u : 3u,prepared};
    }
    qsort(supply,ready+2u,sizeof(*supply),prime_native_supply_compare);
    CettaResourceWave wave = {0};
    bool selected = cetta_resource_wave_select(supply,ready+2u,footprints,ready,&wave);
    free(supply); free(claims); free(footprints);
    if (!selected || wave.admitted < 2u) {
        cetta_resource_wave_free(&wave); free(order); return 0u;
    }
    size_t count = wave.admitted;
    CettaOwnedContinuation *owned = calloc(count,sizeof(*owned));
    if (!owned) { cetta_resource_wave_free(&wave); free(order); return 0u; }
    assert(!owner->parallel_inflight);
    owner->parallel_inflight = owned;
    owner->parallel_inflight_count = count;
    PrimeNativeWork **works = cetta_malloc(count*sizeof(*works));
    size_t n=0u;
    for(size_t i=0u;i<ready;i++)if(wave.decisions[i]==CETTA_WAVE_ADMITTED) {
        owned[n]=*cetta_continuation_hub_at(&owner->hub,order[i]);
        assert(!owned[n].resume_lease);
        works[n]=owned[n].payload;n++;
    }
    /* A wave only prepares. It neither removes an occurrence nor advances
     * the parent selection phase; publication below uses that same agenda. */
    uint64_t quantum=owner->policy.worker_quantum?owner->policy.worker_quantum:1u;
    /* Total per-owner authority is reserved before dispatch. A refill uses
     * four ordinary quanta at most; observation budgets still cap each grant. */
    uint64_t reservation=quantum;
    if (ready_queue && owner->driver.ordinary_refill)
        reservation=quantum>UINT64_MAX/4u?UINT64_MAX:4u*quantum;
    owner->parallel_wave_pending=true;
    owner->parallel_wave_workers=workers;
    owner->parallel_wave_deferred=wave.deferred;
    owner->parallel_wave_cursor=0u;
    bool share_waiter=false;
    for (size_t i=0u;i<count;i++) {
        PrimeNativeControl *child=works[i]->parallel ? works[i]->parallel->child : NULL;
        if (child && child->need_share_waiting) share_waiter=true;
    }
    for (size_t i=0u;i<count;i++) {
        PrimeNativeControl *child=works[i]->parallel ? works[i]->parallel->child : NULL;
        /* A waiting peer permits the normal bounded default producer slice.
         * Explicit worker quanta and the enclosing allowance stay binding. */
        bool claim_holder=share_waiter && child && !child->need_share_waiting &&
            !works[i]->resource_step && !works[i]->dialect && works[i]->parallel &&
            works[i]->parallel->execution.profile==PRIME_NATIVE_EXECUTION_NONE;
        works[i]->parallel->wave_remaining=
            (works[i]->resource_step || works[i]->dialect)?1u:
            claim_holder && !owner->policy.worker_quantum?64u:reservation;
        works[i]->parallel->wave_settled=false;
        works[i]->parallel->attempted=false;
        if(works[i]->dialect)works[i]->parallel->dialect_operation=works[i];
    }
    free(works);free(order);
    cetta_resource_wave_free(&wave);
    *spent_out=prime_native_parallel_resume_wave(owner,budget);
    return true;
}
