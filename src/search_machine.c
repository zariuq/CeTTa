#include "identity_counter.h"
#include "native_cost.h"
#include "search_machine.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* A term to read or, without an atom, the finish of the term below it: what
 * its beginning gave and the uses found before it. */
typedef struct {
    const Atom *atom;
    CettaArgumentUse use;
    uint64_t begun, uses;
} CettaObservationUseWork;

static bool cetta_observation_work_reserve(
        CettaObservationUseWork **work, size_t *capacity,
        size_t needed) {
    if (!work || !capacity)
        return false;
    if (needed <= *capacity)
        return true;
    size_t next = *capacity ? *capacity : 32u;
    while (next < needed) {
        if (next > SIZE_MAX / 2u)
            return false;
        next *= 2u;
    }
    if (next > SIZE_MAX / sizeof(**work))
        return false;
    CettaObservationUseWork *grown =
        realloc(*work, next * sizeof(**work));
    if (!grown)
        return false;
    *work = grown;
    *capacity = next;
    return true;
}

typedef struct {
    VarId variable;
    bool contextual;
} CettaObservedVariable;

static bool cetta_observed_variable_is(const Atom *atom, void *context) {
    const CettaObservedVariable *observed = context;
    return atom->kind == ATOM_VAR &&
        (observed->contextual
             ? var_base_id(atom->var_id) == var_base_id(observed->variable)
             : var_id_eq(atom->var_id, observed->variable));
}

static bool cetta_observed_variable_excluded(const Atom *atom, void *context) {
    const CettaObservedVariable *observed = context;
    return !(observed->contextual
                 ? atom_has_vars(atom)
                 : atom_variable_bloom_may_contain(atom, observed->variable));
}

static bool cetta_observation_value_contains_var(
        BindingValue value, VarId variable) {
    bool contextual = binding_value_is_contextual(value);
    if (contextual && !cetta_frame_identity_eq(var_epoch_suffix(variable), binding_value_epoch(value)))
        return false;
    if (var_id_is_none(variable))
        return false;
    CettaObservedVariable observed = {variable, contextual};
    return atom_shared_any(value.skeleton, cetta_observed_variable_is,
                           cetta_observed_variable_excluded, &observed);
}

bool cetta_observation_atom_contains_var(const Atom *root, VarId variable) {
    return cetta_observation_value_contains_var(
        binding_value_from_atom((Atom *)root), variable);
}

/* ATOM's variables looked for in OTHER, at most *LOOKS of them. */
static bool cetta_observation_variable_shared_with(
        const Atom *atom, const Atom *other, uint32_t depth, uint32_t *looks) {
    if ((atom_variable_bloom(atom) & atom_variable_bloom(other)) == 0u)
        return false;
    if (depth == 0u || *looks == 0u)
        return true;
    if (atom->kind == ATOM_VAR) {
        --*looks;
        return cetta_observation_atom_contains_var(other, atom->var_id);
    }
    for (CettaExprIndex index = 0u;
         atom->kind == ATOM_EXPR && index < atom->expr.len; index++) {
        if (cetta_observation_variable_shared_with(
                atom->expr.elems[index], other, depth - 1u, looks))
            return true;
    }
    return false;
}

bool cetta_observation_atoms_share_variable(const Atom *left, const Atom *right) {
    uint32_t looks = 64u;
    return left && right &&
        cetta_observation_variable_shared_with(left, right, 64u, &looks);
}

bool cetta_observation_environment_var_is_private(
        const Bindings *environment, VarId variable) {
    if (!environment || var_id_is_none(variable))
        return false;
    BindingsIterator iterator = {.bindings = environment};
    Binding logical_binding;
    while (bindings_iterator_next(&iterator, &logical_binding)) {
        const Binding *binding = &logical_binding;
        if (var_id_eq(binding->var_id, variable) ||
            cetta_observation_value_contains_var(binding->value, variable)) {
            return false;
        }
    }
    for (uint32_t index = 0u;
         index < environment->eq_len; index++) {
        const BindingConstraint *constraint =
            &environment->constraints[index];
        if (cetta_observation_value_contains_var(
                constraint->lhs, variable) ||
            cetta_observation_value_contains_var(
                constraint->rhs, variable)) {
            return false;
        }
    }
    return true;
}

static AtomPair cetta_observation_use_pair(CettaObservationUseWork item) {
    return (AtomPair){(uint64_t)(uintptr_t)item.atom, item.use, 0u, 0u};
}

bool cetta_observation_variable_uses_only_unary_consumers(
        const Atom *root, CettaArgumentUse root_use, VarId variable,
        CettaObservationUnaryConsumerPredicate is_consumer,
        CettaArgumentUseJudgment argument_use,
        void *context, uint64_t *uses) {
    if (!root || var_id_is_none(variable) || !is_consumer || !argument_use || !uses)
        return false;
    if (!atom_variable_bloom_may_contain(root, variable))
        return true;

    /* A shared term is read again only if it holds uses, which count at each
     * of its occurrences. */
    AtomPairMemory unused = {0};
    bool only = false;
    CettaObservationUseWork *work = NULL;
    size_t length = 0u;
    size_t capacity = 0u;
    if (!cetta_observation_work_reserve(
            &work, &capacity, 1u)) {
        return false;
    }
    work[length++] = (CettaObservationUseWork){
        .atom = root,
        .use = root_use,
    };
    while (length > 0u) {
        CettaObservationUseWork item = work[--length];
        const Atom *atom = item.atom;
        if (!atom) {
            CettaObservationUseWork read = work[--length];
            if (*uses == item.uses)
                atom_pair_memory_finish(
                    &unused, cetta_observation_use_pair(read), item.begun);
            continue;
        }
        if (atom->kind == ATOM_VAR && var_id_eq(atom->var_id, variable))
            goto done;
        if (atom->kind != ATOM_EXPR ||
            !atom_variable_bloom_may_contain(atom, variable)) {
            continue;
        }

        SymbolId head = atom->expr.len > 0u &&
                        atom->expr.elems[0]->kind == ATOM_SYMBOL
            ? atom_symbol_current_id(atom->expr.elems[0]) : SYMBOL_ID_NONE;
        bool direct_consumer =
            item.use == CETTA_ARGUMENT_RUNS && atom->expr.len == 2u &&
            head != SYMBOL_ID_NONE && is_consumer(context, head) &&
            atom->expr.elems[1]->kind == ATOM_VAR &&
            var_id_eq(atom->expr.elems[1]->var_id, variable);
        if (direct_consumer) {
            if (*uses == UINT64_MAX)
                goto done;
            (*uses)++;
            continue;
        }

        uint64_t begun = atom_pair_memory_begin(&unused, atom->expr.len);
        bool marked = begun > ATOM_PAIR_WORTH;
        if (marked && atom_pair_memory_knows(
                &unused, cetta_observation_use_pair(item)))
            continue;
        if ((uint64_t)atom->expr.len >
                (uint64_t)(SIZE_MAX - 2u - length) ||
            !cetta_observation_work_reserve(
                &work, &capacity,
                length + 2u + (size_t)atom->expr.len))
            goto done;
        if (marked) {
            work[length++] = item;
            work[length++] = (CettaObservationUseWork){
                .begun = begun, .uses = *uses};
        }
        for (CettaExprIndex index = atom->expr.len;
             index > 0u; index--) {
            const Atom *child = atom->expr.elems[index - 1u];
            if (atom_variable_bloom_may_contain(child, variable)) {
                CettaArgumentUse use = CETTA_ARGUMENT_HELD;
                if (item.use == CETTA_ARGUMENT_RUNS)
                    use = argument_use(context, atom, index - 1u);
                else if (item.use == CETTA_ARGUMENT_PAIRS)
                    use = CETTA_ARGUMENT_PAIR;
                else if (item.use == CETTA_ARGUMENT_PAIR &&
                         atom->expr.len == 2u && index == 2u)
                    use = CETTA_ARGUMENT_RUNS;
                work[length++] = (CettaObservationUseWork){
                    .atom = child,
                    .use = use,
                };
            }
        }
    }
    only = true;
done:
    atom_pair_memory_end(&unused);
    free(work);
    return only;
}

static bool cetta_ratio_share_parse(
        const char *name, uint32_t *newest_share) {
    if (!name || !newest_share)
        return false;
    if (strcmp(name, "ratio") == 0) {
        *newest_share = 8u;
        return true;
    }
    if (strncmp(name, "ratio:", 6) != 0 || name[6] == '\0')
        return false;
    uint32_t parsed = 0u;
    for (const unsigned char *cursor =
             (const unsigned char *)name + 6;
         *cursor != '\0'; cursor++) {
        if (*cursor < '0' || *cursor > '9')
            return false;
        uint32_t digit = (uint32_t)(*cursor - '0');
        if (parsed >
            (CETTA_SELECTION_AUTOMATON_STATE_CAPACITY - 1u - digit) /
                10u) {
            return false;
        }
        parsed = parsed * 10u + digit;
    }
    if (parsed >= CETTA_SELECTION_AUTOMATON_STATE_CAPACITY)
        return false;
    *newest_share = parsed;
    return true;
}

static bool cetta_branch_capture_capacity_valid(
    CettaBranchCaptureCapacity capacity) {
    return capacity >= CETTA_BRANCH_CAPTURE_INLINE_ONLY &&
        capacity <= CETTA_BRANCH_CAPTURE_MULTI_SHOT;
}

static bool cetta_branch_storage_mode_valid(
    CettaBranchStorageMode mode) {
    return mode >= CETTA_BRANCH_STORAGE_INLINE &&
        mode <= CETTA_BRANCH_STORAGE_OWNED_MULTI_SHOT;
}

const char *cetta_search_controller_policy_name(
    CettaSearchControllerPolicy policy) {
    switch (policy) {
    case CETTA_SEARCH_CONTROLLER_INLINE_DEPTH_FIRST:
        return "inline-depth-first";
    case CETTA_SEARCH_CONTROLLER_FIFO:
        return "fifo";
    case CETTA_SEARCH_CONTROLLER_RATIO:
        return "ratio";
    }
    return NULL;
}

bool cetta_search_controller_policy_parse(
    const char *name, CettaSearchControllerPolicy *policy) {
    if (!name || !policy)
        return false;
    if (strcmp(name, "inline-depth-first") == 0) {
        *policy = CETTA_SEARCH_CONTROLLER_INLINE_DEPTH_FIRST;
        return true;
    }
    if (strcmp(name, "fifo") == 0) {
        *policy = CETTA_SEARCH_CONTROLLER_FIFO;
        return true;
    }
    uint32_t newest_share = 0u;
    if (cetta_ratio_share_parse(name, &newest_share)) {
        *policy = CETTA_SEARCH_CONTROLLER_RATIO;
        return true;
    }
    return false;
}

bool cetta_selection_automaton_valid(
    const CettaSelectionAutomaton *automaton) {
    if (!automaton || automaton->state_count == 0u ||
        automaton->state_count >
            CETTA_SELECTION_AUTOMATON_STATE_CAPACITY ||
        automaton->state >= automaton->state_count) {
        return false;
    }
    for (uint32_t i = 0; i < automaton->state_count; i++) {
        if (automaton->next[i] >= automaton->state_count)
            return false;
        if (automaton->lane[i] != CETTA_SELECTION_LANE_OLDEST &&
            automaton->lane[i] != CETTA_SELECTION_LANE_NEWEST)
            return false;
    }
    return true;
}

bool cetta_selection_automaton_fifo(
    CettaSelectionAutomaton *automaton) {
    if (!automaton)
        return false;
    memset(automaton, 0, sizeof(*automaton));
    automaton->state_count = 1u;
    automaton->lane[0] = CETTA_SELECTION_LANE_OLDEST;
    automaton->next[0] = 0u;
    return true;
}

bool cetta_selection_automaton_same_graph(
        const CettaSelectionAutomaton *left,
        const CettaSelectionAutomaton *right) {
    if (!cetta_selection_automaton_valid(left) ||
        !cetta_selection_automaton_valid(right) ||
        left->state_count != right->state_count)
        return false;
    for (uint32_t i = 0u; i < left->state_count; i++) {
        if (left->lane[i] != right->lane[i] || left->next[i] != right->next[i])
            return false;
    }
    return true;
}

bool cetta_selection_automaton_lifo(
    CettaSelectionAutomaton *automaton) {
    if (!automaton)
        return false;
    memset(automaton, 0, sizeof(*automaton));
    automaton->state_count = 1u;
    automaton->lane[0] = CETTA_SELECTION_LANE_NEWEST;
    automaton->next[0] = 0u;
    return true;
}

bool cetta_selection_automaton_ratio(
    uint32_t newest_share,
    CettaSelectionAutomaton *automaton) {
    if (!automaton ||
        newest_share >=
            CETTA_SELECTION_AUTOMATON_STATE_CAPACITY) {
        return false;
    }
    memset(automaton, 0, sizeof(*automaton));
    automaton->state_count = newest_share + 1u;
    for (uint32_t i = 0; i < newest_share; i++) {
        automaton->lane[i] = CETTA_SELECTION_LANE_NEWEST;
        automaton->next[i] = i + 1u;
    }
    automaton->lane[newest_share] = CETTA_SELECTION_LANE_OLDEST;
    automaton->next[newest_share] = 0u;
    return true;
}

bool cetta_selection_automaton_has_recurrent_oldest(
    const CettaSelectionAutomaton *automaton) {
    if (!cetta_selection_automaton_valid(automaton))
        return false;
    /* A deterministic tick automaton has one cycle reachable from the
     * current state.  Walk state_count steps to enter it, then inspect one
     * complete lap for an OLDEST state. */
    uint32_t state = automaton->state;
    for (uint32_t i = 0; i < automaton->state_count; i++)
        state = automaton->next[state];
    uint32_t lap = state;
    do {
        if (automaton->lane[lap] == CETTA_SELECTION_LANE_OLDEST)
            return true;
        lap = automaton->next[lap];
    } while (lap != state);
    return false;
}

bool cetta_selection_automaton_select(
    CettaSelectionAutomaton *automaton,
    size_t length,
    size_t *index) {
    if (!cetta_selection_automaton_valid(automaton) ||
        length == 0u || !index) {
        return false;
    }
    if (length == 1u) {
        *index = 0u;
        return true;
    }
    CettaSelectionLane lane =
        (CettaSelectionLane)automaton->lane[automaton->state];
    automaton->state = automaton->next[automaton->state];
    *index = lane == CETTA_SELECTION_LANE_OLDEST ? 0u : length - 1u;
    return true;
}

bool cetta_selection_automaton_parse(
    const char *name,
    CettaSelectionAutomaton *automaton) {
    if (!name || !automaton)
        return false;
    if (strcmp(name, "fifo") == 0)
        return cetta_selection_automaton_fifo(automaton);
    if (strcmp(name, "lifo") == 0)
        return cetta_selection_automaton_lifo(automaton);
    uint32_t newest_share = 0u;
    return cetta_ratio_share_parse(name, &newest_share) &&
        cetta_selection_automaton_ratio(newest_share, automaton);
}

static bool cetta_observation_demand_valid(
        CettaObservationDemand demand) {
    if (demand.completion < CETTA_OBSERVATION_FIRST ||
        demand.completion > CETTA_OBSERVATION_UNDETERMINED) {
        return false;
    }
    return demand.completion == CETTA_OBSERVATION_FINITE_PREFIX ||
        demand.prefix_limit == 0u;
}

static bool cetta_observation_algebra_valid(
        CettaObservationAlgebra algebra) {
    return algebra >=
               CETTA_OBSERVATION_ALGEBRA_EXACT_OCCURRENCES &&
        algebra <=
               CETTA_OBSERVATION_ALGEBRA_IDEMPOTENT_FOLD;
}

bool cetta_observation_contract_valid(
        CettaObservationContract contract) {
    if (!cetta_observation_demand_valid(contract.demand) ||
        !cetta_observation_algebra_valid(contract.algebra)) {
        return false;
    }
    if (contract.algebra == CETTA_OBSERVATION_ALGEBRA_EXISTENCE)
        return cetta_observation_contract_is_existence(contract);
    /* A fold consumes its whole stream: an affine fold in order, a
     * commutative fold as a bag. */
    if (contract.algebra == CETTA_OBSERVATION_ALGEBRA_AFFINE_FOLD)
        return contract.demand.completion ==
                   CETTA_OBSERVATION_ORDERED_STREAM &&
            contract.demand.prefix_limit == 0u;
    if (contract.algebra == CETTA_OBSERVATION_ALGEBRA_COMMUTATIVE_FOLD ||
        contract.algebra == CETTA_OBSERVATION_ALGEBRA_IDEMPOTENT_FOLD)
        return contract.demand.completion ==
                   CETTA_OBSERVATION_COMPLETE_BAG &&
            contract.demand.prefix_limit == 0u;
    /* Only complete preferred/fallback count has a physical weighted-answer
     * presentation today.  Do not admit unused combinations as latent API. */
    return contract.algebra !=
               CETTA_OBSERVATION_ALGEBRA_PREFERRED_FALLBACK_COUNT ||
        (contract.demand.completion ==
             CETTA_OBSERVATION_COMPLETE_BAG &&
         contract.demand.prefix_limit == 0u);
}

static bool cetta_control_batch_authority_valid(
        CettaControlBatchAuthority authority) {
    return authority >= CETTA_CONTROL_BATCH_SINGLETON_ONLY &&
        authority <= CETTA_CONTROL_BATCH_SERIALIZABLE;
}

static bool cetta_control_branch_authority_valid(
        CettaControlBranchAuthority authority) {
    return authority >= CETTA_CONTROL_BRANCH_GENERAL &&
        authority <= CETTA_CONTROL_BRANCH_SINGLE_PATH;
}

static bool cetta_control_plan_valid(const CettaControlPlan *plan) {
    return plan &&
        plan->readout >= CETTA_OBSERVATION_FIRST &&
        plan->readout <= CETTA_OBSERVATION_UNDETERMINED &&
        plan->activation >= CETTA_CONTROL_ACTIVATE_NONE &&
        plan->activation <= CETTA_CONTROL_ACTIVATE_BULK &&
        (plan->readout == CETTA_OBSERVATION_FINITE_PREFIX ||
         plan->prefix_limit == 0u);
}

bool cetta_control_plan_derive(
        CettaObservationDemand demand,
        CettaControlBranchAuthority branch_authority,
        CettaControlBatchAuthority batch_authority,
        CettaControlPlan *plan) {
    if (!plan || !cetta_observation_demand_valid(demand) ||
        !cetta_control_branch_authority_valid(branch_authority) ||
        !cetta_control_batch_authority_valid(batch_authority)) {
        return false;
    }
    CettaControlPlan prepared = {
        .readout = demand.completion,
        .activation = CETTA_CONTROL_ACTIVATE_CONTROLLED,
        .prefix_limit =
            demand.completion == CETTA_OBSERVATION_FINITE_PREFIX
                ? demand.prefix_limit : 0u,
    };
    if (demand.completion == CETTA_OBSERVATION_FINITE_PREFIX &&
        demand.prefix_limit == 0u) {
        prepared.activation = CETTA_CONTROL_ACTIVATE_NONE;
    } else if (branch_authority ==
               CETTA_CONTROL_BRANCH_SINGLE_PATH) {
        prepared.activation = CETTA_CONTROL_ACTIVATE_SINGLE_PATH;
    } else if (demand.completion == CETTA_OBSERVATION_COMPLETE_BAG &&
               batch_authority == CETTA_CONTROL_BATCH_SERIALIZABLE) {
        prepared.activation = CETTA_CONTROL_ACTIVATE_BULK;
    }
    *plan = prepared;
    return true;
}

bool cetta_control_plan_observation_satisfied(
        const CettaControlPlan *plan, uint64_t observed) {
    if (!cetta_control_plan_valid(plan)) {
        return false;
    }
    if (plan->readout == CETTA_OBSERVATION_FIRST)
        return observed != 0u;
    if (plan->readout == CETTA_OBSERVATION_FINITE_PREFIX)
        return observed >= plan->prefix_limit;
    return false;
}

CettaBranchCaptureCapacity cetta_branch_capture_weakest(
    CettaBranchCaptureCapacity first,
    CettaBranchCaptureCapacity second) {
    if (!cetta_branch_capture_capacity_valid(first) ||
        !cetta_branch_capture_capacity_valid(second)) {
        return CETTA_BRANCH_CAPTURE_INLINE_ONLY;
    }
    return first < second ? first : second;
}

bool cetta_branch_capture_admits(
    CettaBranchCaptureCapacity available,
    CettaBranchStorageMode requested) {
    if (!cetta_branch_capture_capacity_valid(available) ||
        !cetta_branch_storage_mode_valid(requested)) {
        return false;
    }
    CettaBranchCaptureCapacity required =
        requested == CETTA_BRANCH_STORAGE_OWNED_MULTI_SHOT
            ? CETTA_BRANCH_CAPTURE_MULTI_SHOT
            : requested == CETTA_BRANCH_STORAGE_EXCLUSIVE_ONE_SHOT
                ? CETTA_BRANCH_CAPTURE_ONE_SHOT
                : CETTA_BRANCH_CAPTURE_INLINE_ONLY;
    return available >= required;
}

bool cetta_branch_storage_admit_exact(
    CettaBranchCaptureCapacity available,
    CettaBranchStorageMode requested,
    CettaBranchStorageMode *admitted) {
    if (!admitted ||
        !cetta_branch_capture_admits(available, requested)) {
        return false;
    }
    *admitted = requested;
    return true;
}

bool cetta_branch_authority_token_equal(
    const CettaBranchAuthorityToken *left,
    const CettaBranchAuthorityToken *right) {
    if (!left || !right || left->length != right->length ||
        left->length > CETTA_BRANCH_AUTHORITY_TOKEN_WORD_CAPACITY) {
        return false;
    }
    return left->length == 0u ||
        memcmp(left->words, right->words,
               (size_t)left->length * sizeof(left->words[0])) == 0;
}

static bool cetta_continuation_provider_valid(
    const CettaContinuationProvider *provider) {
    return provider && provider->representation_name &&
        provider->representation_name[0] != '\0' &&
        provider->ownership.capture && provider->ownership.restore &&
        provider->ownership.destroy;
}

const char *cetta_continuation_machine_representation_name(
    CettaContinuationMachine machine) {
    return cetta_continuation_provider_valid(machine.provider)
        ? machine.provider->representation_name : NULL;
}

void cetta_owned_continuation_init(
    CettaOwnedContinuation *continuation) {
    if (continuation)
        *continuation = (CettaOwnedContinuation){0};
}

void cetta_owned_continuation_destroy(
    CettaOwnedContinuation *continuation) {
    if (!continuation)
        return;
    if (continuation->payload &&
        cetta_continuation_provider_valid(continuation->provider)) {
        continuation->provider->ownership.destroy(continuation->payload);
    }
    *continuation = (CettaOwnedContinuation){0};
}

CettaContinuationStatus cetta_continuation_capture(
    CettaContinuationMachine machine,
    CettaOwnedContinuation *continuation) {
    if (!machine.machine ||
        !cetta_continuation_provider_valid(machine.provider) ||
        !continuation || continuation->payload || continuation->provider ||
        continuation->occurrence_id != 0u ||
        continuation->parent_occurrence_id != 0u) {
        return CETTA_CONTINUATION_UNSUPPORTED;
    }
    void *payload = NULL;
    CettaContinuationStatus status =
        machine.provider->ownership.capture(machine.machine, &payload);
    if (status != CETTA_CONTINUATION_READY) {
        if (payload)
            machine.provider->ownership.destroy(payload);
        return status;
    }
    if (!payload)
        return CETTA_CONTINUATION_UNSUPPORTED;
    continuation->payload = payload;
    continuation->provider = machine.provider;
    return CETTA_CONTINUATION_READY;
}

CettaContinuationStatus cetta_continuation_restore(
    CettaContinuationMachine machine,
    CettaOwnedContinuation *continuation) {
    if (!machine.machine ||
        !cetta_continuation_provider_valid(machine.provider) ||
        !continuation || !continuation->payload ||
        continuation->provider != machine.provider) {
        return CETTA_CONTINUATION_UNSUPPORTED;
    }
    CettaContinuationStatus status =
        machine.provider->ownership.restore(
            machine.machine, &continuation->payload);
    if (status == CETTA_CONTINUATION_READY) {
        if (continuation->payload)
            return CETTA_CONTINUATION_UNSUPPORTED;
        *continuation = (CettaOwnedContinuation){0};
    }
    return status;
}

bool cetta_owned_continuation_storage(
    const CettaOwnedContinuation *continuation,
    CettaContinuationStorage *storage) {
    return continuation && continuation->payload &&
        cetta_continuation_provider_valid(continuation->provider) &&
        continuation->provider->ownership.storage &&
        storage && continuation->provider->ownership.storage(
            continuation->payload, storage) &&
        (storage->shared_bytes == 0u || storage->shared_identity);
}

void cetta_owned_continuation_storage_census(
        const CettaOwnedContinuation *continuation,
        CettaStorageCensus *census) {
    if (!continuation || !continuation->payload)
        return;
    if (!cetta_continuation_provider_valid(continuation->provider)) {
        cetta_storage_refuse(census, "InvalidContinuationProvider");
        return;
    }
    CettaStorageVisitor visit = continuation->provider->ownership.storage_census;
    if (!visit) {
        cetta_storage_refuse(census, "OpaqueContinuationOwner");
        return;
    }
    cetta_storage_schedule(census, continuation->payload, visit);
}

static bool cetta_continuation_component_valid(
        CettaContinuationComponent component) {
    return component >= CETTA_CONTINUATION_COMPONENT_AUTHORITY &&
        component < CETTA_CONTINUATION_COMPONENT_COUNT;
}

const char *cetta_owned_continuation_component_representation(
        const CettaOwnedContinuation *continuation,
        CettaContinuationComponent component) {
    if (!continuation || !continuation->payload ||
        !cetta_continuation_provider_valid(continuation->provider) ||
        !cetta_continuation_component_valid(component)) {
        return NULL;
    }
    const char *name =
        continuation->provider->components.representation[component];
    return name && name[0] != '\0' ? name : NULL;
}

bool cetta_owned_continuation_component_storage(
        const CettaOwnedContinuation *continuation,
        CettaContinuationComponent component,
        CettaContinuationStorage *storage) {
    if (!continuation || !continuation->payload ||
        !cetta_continuation_provider_valid(continuation->provider) ||
        !cetta_continuation_component_valid(component) || !storage ||
        !cetta_owned_continuation_component_representation(
            continuation, component) ||
        !continuation->provider->components.storage) {
        return false;
    }
    *storage = (CettaContinuationStorage){0};
    return continuation->provider->components.storage(
            continuation->payload, component, storage) &&
        (storage->shared_bytes == 0u || storage->shared_identity);
}

void cetta_continuation_trace_init(
    CettaContinuationTrace *trace) {
    if (trace)
        *trace = (CettaContinuationTrace){0};
}

void cetta_continuation_trace_destroy(
    CettaContinuationTrace *trace) {
    if (!trace)
        return;
    free(trace->bytes);
    *trace = (CettaContinuationTrace){0};
}

CettaContinuationStatus cetta_owned_continuation_trace(
        const CettaOwnedContinuation *continuation,
        CettaContinuationTrace *trace) {
    if (!continuation || !continuation->payload ||
        !cetta_continuation_provider_valid(continuation->provider) ||
        !continuation->provider->projection.trace || !trace || trace->bytes ||
        trace->length != 0u || trace->projection_identity != 0u) {
        return CETTA_CONTINUATION_UNSUPPORTED;
    }
    CettaContinuationStatus status = continuation->provider->projection.trace(
        continuation->payload, trace);
    if (status != CETTA_CONTINUATION_READY || !trace->bytes ||
        trace->length == 0u || trace->projection_identity == 0u) {
        cetta_continuation_trace_destroy(trace);
        return status == CETTA_CONTINUATION_READY
            ? CETTA_CONTINUATION_UNSUPPORTED : status;
    }
    return CETTA_CONTINUATION_READY;
}

static void cetta_controller_identity_permutation(
        size_t *permutation, size_t length) {
    for (size_t i = 0u; i < length; i++)
        permutation[i] = i;
}

static bool cetta_controller_permutation_complete(
        const size_t *permutation, size_t length) {
    if (length == 0u)
        return true;
    if (!permutation)
        return false;
    uint8_t inline_seen[64] = {0};
    uint8_t *seen = length <= sizeof(inline_seen)
        ? inline_seen : calloc(length, sizeof(*seen));
    if (!seen)
        return false;
    bool complete = true;
    for (size_t i = 0u; i < length; i++) {
        size_t selected = permutation[i];
        if (selected >= length || seen[selected]) {
            complete = false;
            break;
        }
        seen[selected] = 1u;
    }
    if (seen != inline_seen)
        free(seen);
    return complete;
}

CettaControllerRankingDecision cetta_controller_rank_complete(
        const CettaControllerBatchRanker *ranker,
        const CettaControllerCandidateView *candidates,
        size_t length,
        size_t *permutation,
        CettaControllerRankingReceipt *receipt) {
    CettaControllerRankingDecision decision =
        CETTA_CONTROLLER_RANKING_IDENTITY_INVALID;
    if (receipt) {
        *receipt = (CettaControllerRankingReceipt){
            .decision = decision,
            .scorer_identity = ranker ? ranker->scorer_identity : 0u,
            .model_revision = ranker ? ranker->model_revision : 0u,
            .candidates = length,
        };
    }
    if (length != 0u && (!candidates || !permutation)) {
        return decision;
    }
    cetta_controller_identity_permutation(permutation, length);
    if (length == 0u) {
        decision = CETTA_CONTROLLER_RANKING_IDENTITY_DEFAULT;
        if (receipt)
            receipt->decision = decision;
        return decision;
    }
    for (size_t i = 0u; i < length; i++) {
        if (candidates[i].occurrence_id == 0u ||
            !candidates[i].continuation) {
            return decision;
        }
    }
    if (!ranker || !ranker->rank) {
        decision = CETTA_CONTROLLER_RANKING_IDENTITY_DEFAULT;
    } else {
        CettaControllerRankStatus status = ranker->rank(
            ranker->context, candidates, length, permutation);
        if (status == CETTA_CONTROLLER_RANK_READY &&
            cetta_controller_permutation_complete(
                permutation, length)) {
            decision = CETTA_CONTROLLER_RANKING_APPLIED;
        } else {
            cetta_controller_identity_permutation(permutation, length);
            decision = status == CETTA_CONTROLLER_RANK_DEFERRED
                ? CETTA_CONTROLLER_RANKING_IDENTITY_DEFERRED
                : CETTA_CONTROLLER_RANKING_IDENTITY_INVALID;
        }
    }
    if (receipt)
        receipt->decision = decision;
    return decision;
}

void cetta_continuation_batch_init(
    CettaContinuationBatch *frontier) {
    if (frontier)
        *frontier = (CettaContinuationBatch){0};
}

void cetta_continuation_batch_destroy(
    CettaContinuationBatch *frontier) {
    if (!frontier)
        return;
    for (size_t i = 0u; i < frontier->length; i++)
        cetta_owned_continuation_destroy(&frontier->items[i]);
    free(frontier->items);
    *frontier = (CettaContinuationBatch){0};
}

CettaContinuationStatus cetta_continuation_expand(
    CettaContinuationMachine machine,
    CettaContinuationBatch *frontier) {
    if (!machine.machine ||
        !cetta_continuation_provider_valid(machine.provider) ||
        !machine.provider->branching.expand || !frontier ||
        frontier->items || frontier->length != 0u) {
        return CETTA_CONTINUATION_UNSUPPORTED;
    }

    void **payloads = NULL;
    size_t length = 0u;
    CettaContinuationStatus status = machine.provider->branching.expand(
        machine.machine, &payloads, &length);
    if (status != CETTA_CONTINUATION_READY ||
        !payloads || length == 0u ||
        length > SIZE_MAX / sizeof(*frontier->items)) {
        if (payloads) {
            for (size_t i = 0u; i < length; i++) {
                if (payloads[i])
                    machine.provider->ownership.destroy(payloads[i]);
            }
            free(payloads);
        }
        return status == CETTA_CONTINUATION_READY
            ? CETTA_CONTINUATION_UNSUPPORTED : status;
    }
    for (size_t i = 0u; i < length; i++) {
        if (payloads[i])
            continue;
        for (size_t j = 0u; j < length; j++) {
            if (payloads[j])
                machine.provider->ownership.destroy(payloads[j]);
        }
        free(payloads);
        return CETTA_CONTINUATION_UNSUPPORTED;
    }

    CettaOwnedContinuation *items =
        cetta_malloc(length * sizeof(*items));
    for (size_t i = 0u; i < length; i++) {
        items[i] = (CettaOwnedContinuation){
            .payload = payloads[i],
            .provider = machine.provider,
        };
    }
    free(payloads);
    frontier->items = items;
    frontier->length = length;
    return CETTA_CONTINUATION_READY;
}

static _Atomic uint64_t next_store_identity = 1u;

void cetta_continuation_store_init(
    CettaContinuationStore *queue) {
    if (queue) {
        *queue = (CettaContinuationStore){0};
        queue->next_occurrence_id = 1u;
        queue->identity = cetta_identity_try_take(&next_store_identity);
        queue->next_lease = 1u;
    }
}

void cetta_continuation_store_destroy(
    CettaContinuationStore *queue) {
    if (!queue)
        return;
    for (size_t i = queue->begin; i < queue->end; i++)
        cetta_owned_continuation_destroy(&queue->items[i]);
    free(queue->items);
    free(queue->leases);
    *queue = (CettaContinuationStore){0};
}

size_t cetta_continuation_store_length(
    const CettaContinuationStore *queue) {
    return queue && queue->end >= queue->begin
        ? queue->end - queue->begin : 0u;
}

const CettaOwnedContinuation *cetta_continuation_store_at(
        const CettaContinuationStore *queue, size_t index) {
    if (!queue || index >= cetta_continuation_store_length(queue))
        return NULL;
    return &queue->items[queue->begin + index];
}

static bool cetta_continuation_store_reserve(
    CettaContinuationStore *queue, size_t additional) {
    if (!queue || queue->begin > queue->end ||
        queue->end > queue->capacity ||
        (queue->capacity != 0u && !queue->items) ||
        additional > SIZE_MAX -
            cetta_continuation_store_length(queue)) {
        return false;
    }
    size_t length = cetta_continuation_store_length(queue);
    if (additional <= queue->capacity - queue->end)
        return true;
    if (queue->begin != 0u) {
        if (length != 0u) {
            cetta_native_cost_charge(CETTA_COST_QUEUE_MOVE, length);
            memmove(
                queue->items, &queue->items[queue->begin],
                length * sizeof(*queue->items));
        }
        queue->mid -= queue->begin;
        queue->begin = 0u;
        queue->end = length;
        if (additional <= queue->capacity - queue->end)
            return true;
    }
    size_t required = length + additional;
    size_t next = queue->capacity ? queue->capacity : 8u;
    while (next < required) {
        if (next > SIZE_MAX / 2u) {
            next = required;
            break;
        }
        next *= 2u;
    }
    if (next > SIZE_MAX / sizeof(*queue->items))
        return false;
    queue->items = cetta_realloc(
        queue->items, next * sizeof(*queue->items));
    queue->capacity = next;
    return true;
}

bool cetta_continuation_store_append(
    CettaContinuationStore *queue,
    CettaOwnedContinuation *continuation) {
    if (!queue || !continuation || !continuation->payload ||
        !continuation->provider || continuation->occurrence_id != 0u ||
        queue->next_occurrence_id == 0u ||
        !cetta_continuation_store_reserve(queue, 1u)) {
        return false;
    }
    continuation->occurrence_id = queue->next_occurrence_id;
    queue->next_occurrence_id = queue->next_occurrence_id == UINT64_MAX
        ? 0u : queue->next_occurrence_id + 1u;
    cetta_native_cost_charge(CETTA_COST_QUEUE_INSERT, 1u);
    queue->items[queue->end++] = *continuation;
    *continuation = (CettaOwnedContinuation){0};
    return true;
}

bool cetta_continuation_store_append_batch(
    CettaContinuationStore *queue,
    CettaContinuationBatch *frontier) {
    if (!queue || !frontier || !frontier->items ||
        frontier->length == 0u) {
        return false;
    }
    for (size_t i = 0u; i < frontier->length; i++) {
        if (!frontier->items[i].payload ||
            frontier->items[i].occurrence_id != 0u ||
            !cetta_continuation_provider_valid(
                frontier->items[i].provider)) {
            return false;
        }
    }
    if (queue->next_occurrence_id == 0u ||
        frontier->length - 1u >
            UINT64_MAX - queue->next_occurrence_id) {
        return false;
    }
    if (!cetta_continuation_store_reserve(
            queue, frontier->length)) {
        return false;
    }
    for (size_t i = 0u; i < frontier->length; i++) {
        frontier->items[i].occurrence_id =
            queue->next_occurrence_id + (uint64_t)i;
    }
    memcpy(&queue->items[queue->end], frontier->items,
           frontier->length * sizeof(*frontier->items));
    queue->end += frontier->length;
    queue->next_occurrence_id =
        frontier->length - 1u ==
                UINT64_MAX - queue->next_occurrence_id
            ? 0u
            : queue->next_occurrence_id +
                (uint64_t)frontier->length;
    free(frontier->items);
    *frontier = (CettaContinuationBatch){0};
    return true;
}

bool cetta_continuation_store_take(
    CettaContinuationStore *queue, size_t index,
    CettaOwnedContinuation *continuation) {
    if (!queue || !continuation || continuation->payload ||
        continuation->provider || continuation->occurrence_id != 0u ||
        continuation->parent_occurrence_id != 0u ||
        index >= cetta_continuation_store_length(queue)) {
        return false;
    }
    cetta_native_cost_charge(CETTA_COST_QUEUE_TAKE, 1u);
    size_t selected = queue->begin + index;
    *continuation = queue->items[selected];
    if (selected == queue->begin) {
        if (queue->mid == queue->begin)
            queue->mid++;
        queue->items[queue->begin++] = (CettaOwnedContinuation){0};
    } else {
        size_t remaining = queue->end - selected - 1u;
        if (remaining != 0u) {
            cetta_native_cost_charge(CETTA_COST_QUEUE_MOVE, remaining);
            memmove(
                &queue->items[selected], &queue->items[selected + 1u],
                remaining * sizeof(*queue->items));
        }
        if (selected < queue->mid)
            queue->mid--;
        queue->items[--queue->end] = (CettaOwnedContinuation){0};
    }
    if (queue->begin == queue->end)
        queue->begin = queue->mid = queue->end = 0u;
    return true;
}

bool cetta_continuation_store_storage(
    const CettaContinuationStore *queue,
    size_t *shared_bytes,
    size_t *exclusive_bytes) {
    if (!queue || !shared_bytes || !exclusive_bytes)
        return false;
    size_t shared = 0u;
    size_t exclusive = 0u;
    for (size_t i = queue->begin; i < queue->end; i++) {
        CettaContinuationStorage item = {0};
        if (!cetta_owned_continuation_storage(
                &queue->items[i], &item) ||
            item.exclusive_bytes > SIZE_MAX - exclusive) {
            return false;
        }
        exclusive += item.exclusive_bytes;
        bool first_shared_identity = item.shared_bytes != 0u;
        for (size_t prior = queue->begin;
             first_shared_identity && prior < i; prior++) {
            CettaContinuationStorage earlier = {0};
            if (!cetta_owned_continuation_storage(
                    &queue->items[prior], &earlier)) {
                return false;
            }
            if (earlier.shared_identity == item.shared_identity)
                first_shared_identity = false;
        }
        if (first_shared_identity) {
            if (item.shared_bytes > SIZE_MAX - shared)
                return false;
            shared += item.shared_bytes;
        }
    }
    *shared_bytes = shared;
    *exclusive_bytes = exclusive;
    return true;
}

bool cetta_continuation_store_component_storage(
        const CettaContinuationStore *store,
        CettaContinuationComponent component,
        size_t *shared_bytes,
        size_t *exclusive_bytes) {
    if (!store || !cetta_continuation_component_valid(component) ||
        !shared_bytes || !exclusive_bytes) {
        return false;
    }
    size_t shared = 0u;
    size_t exclusive = 0u;
    for (size_t i = store->begin; i < store->end; i++) {
        CettaContinuationStorage item = {0};
        if (!cetta_owned_continuation_component_storage(
                &store->items[i], component, &item) ||
            item.exclusive_bytes > SIZE_MAX - exclusive) {
            return false;
        }
        exclusive += item.exclusive_bytes;
        bool first_shared_identity = item.shared_bytes != 0u;
        for (size_t prior = store->begin;
             first_shared_identity && prior < i; prior++) {
            CettaContinuationStorage earlier = {0};
            if (!cetta_owned_continuation_component_storage(
                    &store->items[prior], component, &earlier)) {
                return false;
            }
            if (earlier.shared_identity == item.shared_identity)
                first_shared_identity = false;
        }
        if (first_shared_identity) {
            if (item.shared_bytes > SIZE_MAX - shared)
                return false;
            shared += item.shared_bytes;
        }
    }
    *shared_bytes = shared;
    *exclusive_bytes = exclusive;
    return true;
}

bool cetta_continuation_hub_init(
        CettaContinuationHub *hub,
        const CettaSelectionAutomaton *schedule,
        CettaSelectionDuty selection_duty,
        const CettaControlPlan *plan) {
    if (!hub || !schedule ||
        !cetta_selection_automaton_valid(schedule) ||
        (selection_duty != CETTA_SELECTION_DUTY_NONE &&
         selection_duty !=
             CETTA_SELECTION_DUTY_RECURRENT_OLDEST) ||
        (selection_duty ==
             CETTA_SELECTION_DUTY_RECURRENT_OLDEST &&
         !cetta_selection_automaton_has_recurrent_oldest(
             schedule)) ||
        !cetta_control_plan_valid(plan) ||
        plan->activation != CETTA_CONTROL_ACTIVATE_CONTROLLED) {
        return false;
    }
    *hub = (CettaContinuationHub){
        .schedule = *schedule,
        .selection_duty = selection_duty,
        .plan = *plan,
        .initialized = true,
    };
    hub->schedule.state = 0u;
    cetta_continuation_store_init(&hub->store);
    return true;
}

void cetta_continuation_hub_destroy(CettaContinuationHub *hub) {
    if (!hub)
        return;
    cetta_continuation_store_destroy(&hub->store);
    *hub = (CettaContinuationHub){0};
}

size_t cetta_continuation_hub_length(
        const CettaContinuationHub *hub) {
    return hub && hub->initialized
        ? cetta_continuation_store_length(&hub->store) : 0u;
}

const CettaOwnedContinuation *cetta_continuation_hub_at(
        const CettaContinuationHub *hub, size_t index) {
    return hub && hub->initialized
        ? cetta_continuation_store_at(&hub->store, index) : NULL;
}

bool cetta_continuation_hub_select(
        CettaContinuationHub *hub,
        CettaSelectionLane *lane,
        size_t *index) {
    if (!hub || !hub->initialized || !lane || !index ||
        hub->schedule.state >= hub->schedule.state_count) {
        return false;
    }
    *lane = (CettaSelectionLane)
        hub->schedule.lane[hub->schedule.state];
    if (!hub->fair_descent)
        return cetta_selection_automaton_select(
            &hub->schedule, cetta_continuation_hub_length(hub), index);
    size_t length = cetta_continuation_hub_length(hub);
    size_t old_length = hub->store.mid - hub->store.begin;
    size_t deep_length = hub->store.end - hub->store.mid;
    size_t chosen = 0u;
    /* The automaton supplies the lane; the regions supply the occurrence. */
    if (!cetta_selection_automaton_select(&hub->schedule, length, &chosen))
        return false;
    if (length == 1u) {
        /* A singleton is controller-free; its successors keep descending. */
        *lane = CETTA_SELECTION_LANE_NEWEST;
    } else if (*lane == CETTA_SELECTION_LANE_NEWEST) {
        chosen = deep_length ? length - 1u : old_length - 1u;
    } else {
        bool old_region = old_length &&
            (hub->oldest_from_old_region || !deep_length);
        chosen = old_region ? 0u : old_length;
        hub->oldest_from_old_region = !old_region;
    }
    hub->last_lane = *lane;
    *index = chosen;
    return true;
}

bool cetta_continuation_hub_enable_fair_descent(CettaContinuationHub *hub) {
    if (!hub || !hub->initialized || cetta_continuation_hub_length(hub) ||
        hub->selection_duty != CETTA_SELECTION_DUTY_RECURRENT_OLDEST)
        return false;
    hub->fair_descent = true;
    hub->last_lane = CETTA_SELECTION_LANE_NEWEST;
    hub->oldest_from_old_region = true;
    return true;
}

/* Under fair descent, what follows an oldest selection is queued at the back
 * of the old region; anything else at the end of the deep region. */
static bool cetta_continuation_hub_place(
        CettaContinuationHub *hub, CettaOwnedContinuation *continuation,
        bool fresh) {
    CettaContinuationStore *store = &hub->store;
    if (!hub->fair_descent || hub->last_lane != CETTA_SELECTION_LANE_OLDEST)
        return fresh ? cetta_continuation_store_append(store, continuation)
                     : false;
    if (fresh) {
        if (!continuation->payload || !continuation->provider ||
            continuation->occurrence_id != 0u ||
            store->next_occurrence_id == 0u)
            return false;
    }
    if (!cetta_continuation_store_reserve(store, 1u))
        return false;
    size_t deep_length = store->end - store->mid;
    if (deep_length) {
        cetta_native_cost_charge(CETTA_COST_QUEUE_MOVE, deep_length);
        memmove(&store->items[store->mid + 1u], &store->items[store->mid],
                deep_length * sizeof(*store->items));
    }
    if (fresh) {
        continuation->occurrence_id = store->next_occurrence_id;
        store->next_occurrence_id = store->next_occurrence_id == UINT64_MAX
            ? 0u : store->next_occurrence_id + 1u;
    }
    cetta_native_cost_charge(CETTA_COST_QUEUE_INSERT, 1u);
    store->items[store->mid++] = *continuation;
    store->end++;
    *continuation = (CettaOwnedContinuation){0};
    return true;
}

bool cetta_continuation_hub_switch_schedule(
        CettaContinuationHub *hub,
        const CettaSelectionAutomaton *schedule) {
    if (!hub || !hub->initialized || !schedule ||
        !cetta_selection_automaton_valid(schedule) ||
        (hub->selection_duty ==
             CETTA_SELECTION_DUTY_RECURRENT_OLDEST &&
         !cetta_selection_automaton_has_recurrent_oldest(
             schedule))) {
        return false;
    }
    hub->schedule = *schedule;
    hub->schedule.state = 0u;
    return true;
}

static size_t continuation_lease_index(const CettaContinuationStore *store,
                                      const CettaOwnedContinuation *owned) {
    if (!store || !owned || !owned->resume_store ||
        owned->resume_store != store->identity || !owned->resume_lease)
        return SIZE_MAX;
    for (size_t i = 0u; i < store->lease_length; i++) {
        cetta_native_cost_charge(CETTA_COST_QUEUE_VISIT,1u);
        const CettaContinuationLease *lease = &store->leases[i];
        if (lease->occurrence == owned->occurrence_id && lease->lease == owned->resume_lease &&
            lease->payload == owned->payload && lease->provider == owned->provider)
            return i;
    }
    return SIZE_MAX;
}

static bool continuation_handle_equal(const CettaOwnedContinuation *left,
                                      const CettaOwnedContinuation *right) {
    return left->payload == right->payload &&
        left->provider == right->provider &&
        left->occurrence_id == right->occurrence_id &&
        left->parent_occurrence_id == right->parent_occurrence_id &&
        left->resume_store == right->resume_store &&
        left->resume_lease == right->resume_lease;
}

CettaContinuationStatus cetta_continuation_hub_copy_prepared(
        const CettaContinuationHub *source,
        CettaContinuationTransport *transport, size_t length,
        CettaContinuationHub *destination) {
    if (!source || !destination || source == destination ||
        !source->initialized || destination->initialized ||
        destination->store.items || destination->store.leases ||
        !cetta_selection_automaton_valid(&source->schedule) ||
        !cetta_control_plan_valid(&source->plan) ||
        source->plan.activation != CETTA_CONTROL_ACTIVATE_CONTROLLED ||
        (source->selection_duty != CETTA_SELECTION_DUTY_NONE &&
         source->selection_duty != CETTA_SELECTION_DUTY_RECURRENT_OLDEST) ||
        (source->selection_duty == CETTA_SELECTION_DUTY_RECURRENT_OLDEST &&
         !cetta_selection_automaton_has_recurrent_oldest(&source->schedule))) {
        return CETTA_CONTINUATION_UNSUPPORTED;
    }
    const CettaContinuationStore *store = &source->store;
    if (!store->identity || store->begin > store->end ||
        store->end > store->capacity ||
        (store->capacity && !store->items) ||
        store->lease_length > store->lease_capacity ||
        (store->lease_capacity && !store->leases) ||
        store->capacity > SIZE_MAX / sizeof(*store->items) ||
        store->lease_capacity > SIZE_MAX / sizeof(*store->leases)) {
        return CETTA_CONTINUATION_UNSUPPORTED;
    }
    size_t queued = store->end - store->begin;
    if (store->lease_length > SIZE_MAX - queued ||
        length != queued + store->lease_length || (length && !transport)) {
        return CETTA_CONTINUATION_UNSUPPORTED;
    }

    /* Exact membership plus injective occurrence keys and equal cardinality
     * checks coverage of both the queue and the externally owned leases.
     * Payload addresses are deliberately not used as occurrence keys. */
    for (size_t i = 0u; i < length; i++) {
        const CettaOwnedContinuation *owned = transport[i].source;
        const CettaOwnedContinuation *prepared = &transport[i].prepared;
        if (!owned || !owned->payload || !owned->occurrence_id ||
            !cetta_continuation_provider_valid(owned->provider) ||
            !prepared->payload || prepared->provider != owned->provider ||
            prepared->occurrence_id || prepared->parent_occurrence_id ||
            prepared->resume_store || prepared->resume_lease ||
            (store->next_occurrence_id &&
             owned->occurrence_id >= store->next_occurrence_id)) {
            return CETTA_CONTINUATION_UNSUPPORTED;
        }
        for (size_t prior = 0u; prior < i; prior++) {
            cetta_native_cost_charge(CETTA_COST_QUEUE_VISIT, 1u);
            const CettaOwnedContinuation *earlier = transport[prior].source;
            if (earlier->occurrence_id == owned->occurrence_id ||
                (owned->resume_lease &&
                 earlier->resume_lease == owned->resume_lease)) {
                return CETTA_CONTINUATION_UNSUPPORTED;
            }
        }
        if (owned->resume_lease) {
            if ((store->next_lease && owned->resume_lease >= store->next_lease) ||
                continuation_lease_index(store, owned) == SIZE_MAX) {
                return CETTA_CONTINUATION_INVALIDATED;
            }
        } else {
            bool found = false;
            if (owned->resume_store)
                return CETTA_CONTINUATION_INVALIDATED;
            for (size_t q = store->begin; q < store->end; q++) {
                cetta_native_cost_charge(CETTA_COST_QUEUE_VISIT, 1u);
                if (continuation_handle_equal(owned, &store->items[q])) {
                    found = true;
                    break;
                }
            }
            if (!found)
                return CETTA_CONTINUATION_INVALIDATED;
        }
    }

    CettaContinuationHub copy = *source;
    copy.store.items = NULL;
    copy.store.leases = NULL;
    if (store->capacity) {
        copy.store.items = calloc(store->capacity, sizeof(*store->items));
        if (!copy.store.items)
            return CETTA_CONTINUATION_CAPACITY;
        cetta_native_cost_charge(CETTA_COST_FRAME_ALLOCATE, 1u);
    }
    if (store->lease_capacity) {
        copy.store.leases = calloc(store->lease_capacity, sizeof(*store->leases));
        if (!copy.store.leases) {
            free(copy.store.items);
            return CETTA_CONTINUATION_CAPACITY;
        }
        cetta_native_cost_charge(CETTA_COST_FRAME_ALLOCATE, 1u);
    }
    copy.store.identity = cetta_identity_try_take(&next_store_identity);
    if (!copy.store.identity) {
        free(copy.store.leases);
        free(copy.store.items);
        return CETTA_CONTINUATION_CAPACITY;
    }

    /* No fallible operation remains. The caller keeps the source and the
     * complete prepared graph quiescent until this ownership move finishes. */
    for (size_t i = 0u; i < length; i++) {
        const CettaOwnedContinuation *owned = transport[i].source;
        CettaOwnedContinuation prepared = *owned;
        prepared.payload = transport[i].prepared.payload;
        prepared.provider = transport[i].prepared.provider;
        if (owned->resume_lease) {
            size_t lease = continuation_lease_index(store, owned);
            prepared.resume_store = copy.store.identity;
            copy.store.leases[lease] = (CettaContinuationLease){
                prepared.occurrence_id, prepared.resume_lease,
                prepared.payload, prepared.provider};
            transport[i].prepared = prepared;
        } else {
            for (size_t q = store->begin; q < store->end; q++) {
                cetta_native_cost_charge(CETTA_COST_QUEUE_VISIT, 1u);
                if (store->items[q].occurrence_id == owned->occurrence_id) {
                    copy.store.items[q] = prepared;
                    break;
                }
            }
            transport[i].prepared = (CettaOwnedContinuation){0};
        }
        cetta_native_cost_charge(CETTA_COST_CAPTURE, 1u);
    }
    *destination = copy;
    return CETTA_CONTINUATION_READY;
}

bool cetta_continuation_hub_take_for_resume(CettaContinuationHub *hub, size_t index,
        CettaOwnedContinuation *owned) {
    if (!hub || !hub->initialized || !owned || owned->payload ||
        !hub->store.identity || !hub->store.next_lease ||
        index >= cetta_continuation_store_length(&hub->store)) return false;
    CettaContinuationStore *store = &hub->store;
    const CettaOwnedContinuation *candidate = cetta_continuation_store_at(store,index);
    if (!candidate || candidate->resume_lease) return false;
    for (size_t i = 0u; i < store->lease_length; i++) {
        cetta_native_cost_charge(CETTA_COST_QUEUE_VISIT,1u);
        if (store->leases[i].occurrence == candidate->occurrence_id) return false;
    }
    if (store->lease_length == store->lease_capacity) {
        size_t capacity = store->lease_capacity ? store->lease_capacity * 2u : 4u;
        if (capacity < store->lease_capacity || capacity > SIZE_MAX / sizeof(*store->leases)) return false;
        void *leases = realloc(store->leases,capacity*sizeof(*store->leases));
        if (!leases) return false;
        store->leases = leases;
        store->lease_capacity = capacity;
        cetta_native_cost_charge(CETTA_COST_FRAME_ALLOCATE,1u);
    }
    if (!cetta_continuation_store_take(store,index,owned)) return false;
    owned->resume_store = store->identity;
    owned->resume_lease = store->next_lease;
    store->next_lease = store->next_lease == UINT64_MAX ? 0u : store->next_lease+1u;
    store->leases[store->lease_length++] = (CettaContinuationLease){
        owned->occurrence_id,owned->resume_lease,owned->payload,owned->provider};
    cetta_native_cost_charge(CETTA_COST_CAPTURE,1u);
    return true;
}

bool cetta_continuation_hub_release_lease(CettaContinuationHub *hub,
        CettaOwnedContinuation *owned) {
    if (!hub || !hub->initialized) return false;
    CettaContinuationStore *store = &hub->store;
    size_t index = continuation_lease_index(store,owned);
    if (index == SIZE_MAX) return false;
    store->leases[index] = store->leases[--store->lease_length];
    owned->resume_store = 0u;
    owned->resume_lease = 0u;
    cetta_native_cost_charge(CETTA_COST_FRAME_RETIRE,1u);
    return true;
}

bool cetta_continuation_hub_requeue(CettaContinuationHub *hub,
        CettaOwnedContinuation *owned) {
    if (!hub || !hub->initialized || !owned || !owned->payload ||
        !owned->provider || !owned->occurrence_id) return false;
    CettaContinuationStore *store = &hub->store;
    size_t lease = continuation_lease_index(store,owned);
    if (lease == SIZE_MAX) return false;
    for (size_t i = store->begin; i < store->end; i++) {
        cetta_native_cost_charge(CETTA_COST_QUEUE_VISIT,1u);
        if (store->items[i].occurrence_id == owned->occurrence_id) return false;
    }
    if (!cetta_continuation_store_reserve(store,1u)) return false;
    store->leases[lease] = store->leases[--store->lease_length];
    owned->resume_store = 0u;
    owned->resume_lease = 0u;
    if (hub->fair_descent && hub->last_lane == CETTA_SELECTION_LANE_OLDEST)
        return cetta_continuation_hub_place(hub, owned, false);
    cetta_native_cost_charge(CETTA_COST_QUEUE_INSERT,1u);
    store->items[store->end++] = *owned;
    *owned = (CettaOwnedContinuation){0};
    return true;
}

bool cetta_continuation_hub_append(
        CettaContinuationHub *hub,
        CettaOwnedContinuation *continuation) {
    return hub && hub->initialized && continuation &&
        cetta_continuation_hub_place(hub, continuation, true);
}

bool cetta_continuation_hub_append_batch(
        CettaContinuationHub *hub,
        CettaContinuationBatch *batch) {
    if (!hub || !hub->initialized)
        return false;
    if (!hub->fair_descent || hub->last_lane != CETTA_SELECTION_LANE_OLDEST)
        return cetta_continuation_store_append_batch(&hub->store, batch);
    /* An oldest service's batch joins the old region one by one, in order. */
    if (!batch || !batch->items || batch->length == 0u)
        return false;
    for (size_t i = 0u; i < batch->length; i++)
        if (!batch->items[i].payload || batch->items[i].occurrence_id != 0u ||
            !cetta_continuation_provider_valid(batch->items[i].provider))
            return false;
    if (!cetta_continuation_store_reserve(&hub->store, batch->length))
        return false;
    for (size_t i = 0u; i < batch->length; i++)
        if (!cetta_continuation_hub_place(hub, &batch->items[i], true))
            return false;
    free(batch->items);
    *batch = (CettaContinuationBatch){0};
    return true;
}

bool cetta_continuation_hub_take(
        CettaContinuationHub *hub, size_t index,
        CettaOwnedContinuation *continuation) {
    return hub && hub->initialized &&
        cetta_continuation_store_take(
            &hub->store, index, continuation);
}

bool cetta_continuation_hub_storage(
        const CettaContinuationHub *hub,
        size_t *shared_bytes,
        size_t *exclusive_bytes) {
    return hub && hub->initialized &&
        cetta_continuation_store_storage(
            &hub->store, shared_bytes, exclusive_bytes);
}

bool cetta_continuation_hub_component_storage(
        const CettaContinuationHub *hub,
        CettaContinuationComponent component,
        size_t *shared_bytes,
        size_t *exclusive_bytes) {
    return hub && hub->initialized &&
        cetta_continuation_store_component_storage(
            &hub->store, component, shared_bytes, exclusive_bytes);
}

size_t cetta_continuation_hub_control_capacity_bytes(
        const CettaContinuationHub *hub) {
    if (!hub || !hub->initialized ||
        hub->store.capacity >
            SIZE_MAX / sizeof(CettaOwnedContinuation)) {
        return 0u;
    }
    return hub->store.capacity * sizeof(CettaOwnedContinuation);
}

static void cetta_continuation_replacement_payloads_destroy(
        const CettaContinuationProvider *provider,
        void **payloads, size_t length) {
    if (!payloads)
        return;
    if (cetta_continuation_provider_valid(provider)) {
        for (size_t i = 0u; i < length; i++) {
            if (payloads[i])
                provider->ownership.destroy(payloads[i]);
        }
    }
    free(payloads);
}

CettaContinuationStatus cetta_continuation_hub_reclaim(
        CettaContinuationHub *hub,
        CettaContinuationReclamationReceipt *receipt) {
    if (receipt)
        *receipt = (CettaContinuationReclamationReceipt){0};
    if (!hub || !hub->initialized)
        return CETTA_CONTINUATION_UNSUPPORTED;
    size_t length = cetta_continuation_hub_length(hub);
    if (length == 0u || length > SIZE_MAX / sizeof(void *))
        return CETTA_CONTINUATION_DEFERRED;
    CettaOwnedContinuation *first = &hub->store.items[hub->store.begin];
    const CettaContinuationProvider *provider = first->provider;
    if (!first->payload || !cetta_continuation_provider_valid(provider) ||
        !provider->maintenance.reclaim) {
        return CETTA_CONTINUATION_DEFERRED;
    }
    if (provider->maintenance.reclaim_due &&
        !provider->maintenance.reclaim_due(first->payload)) {
        return CETTA_CONTINUATION_DEFERRED;
    }
    const void **sources = malloc(length * sizeof(*sources));
    if (!sources)
        return CETTA_CONTINUATION_CAPACITY;
    for (size_t i = 0u; i < length; i++) {
        CettaOwnedContinuation *item =
            &hub->store.items[hub->store.begin + i];
        if (!item->payload || item->provider != provider) {
            free(sources);
            return CETTA_CONTINUATION_UNSUPPORTED;
        }
        sources[i] = item->payload;
    }

    void **replacements = NULL;
    CettaContinuationReclamationReceipt prepared = {0};
    CettaContinuationStatus status = provider->maintenance.reclaim(
        sources, length, &replacements, &prepared);
    free(sources);
    if (status != CETTA_CONTINUATION_READY) {
        cetta_continuation_replacement_payloads_destroy(
            provider, replacements, length);
        return status;
    }
    if (!replacements || prepared.live_occurrences != length) {
        cetta_continuation_replacement_payloads_destroy(
            provider, replacements, length);
        return CETTA_CONTINUATION_UNSUPPORTED;
    }
    for (size_t i = 0u; i < length; i++) {
        CettaOwnedContinuation prepared_item = {
            .payload = replacements[i],
            .provider = provider,
        };
        CettaContinuationStorage prepared_storage = {0};
        if (cetta_owned_continuation_storage(
                &prepared_item, &prepared_storage)) {
            continue;
        }
        cetta_continuation_replacement_payloads_destroy(
            provider, replacements, length);
        return CETTA_CONTINUATION_UNSUPPORTED;
    }

    for (size_t i = 0u; i < length; i++) {
        CettaOwnedContinuation *item =
            &hub->store.items[hub->store.begin + i];
        provider->ownership.destroy(item->payload);
        item->payload = replacements[i];
    }
    free(replacements);
    if (receipt)
        *receipt = prepared;
    return CETTA_CONTINUATION_READY;
}

bool cetta_continuation_hub_observe(
        CettaContinuationHub *hub, uint64_t occurrences) {
    if (!hub || !hub->initialized)
        return false;
    hub->observed_occurrences = occurrences >
            UINT64_MAX - hub->observed_occurrences
        ? UINT64_MAX
        : hub->observed_occurrences + occurrences;
    return cetta_control_plan_observation_satisfied(
        &hub->plan, hub->observed_occurrences);
}

bool search_context_init(SearchContext *ctx, const Bindings *base,
                         Arena *scratch_arena) {
    ctx->scratch_arena = scratch_arena;
    ctx->owns_scratch_arena = false;
    if (!ctx->scratch_arena) {
        arena_init(&ctx->owned_scratch_arena);
        arena_set_runtime_kind(&ctx->owned_scratch_arena,
                               CETTA_ARENA_RUNTIME_KIND_SCRATCH);
        ctx->scratch_arena = &ctx->owned_scratch_arena;
        ctx->owns_scratch_arena = true;
    }
    if (bindings_builder_init(&ctx->bindings, base))
        return true;
    if (ctx->owns_scratch_arena) {
        arena_free(&ctx->owned_scratch_arena);
        ctx->scratch_arena = NULL;
        ctx->owns_scratch_arena = false;
    }
    return false;
}

bool search_context_init_bindings_only(
        SearchContext *ctx, const Bindings *base) {
    if (!ctx)
        return false;
    ctx->scratch_arena = NULL;
    ctx->owns_scratch_arena = false;
    ctx->owned_scratch_arena = (Arena){0};
    return bindings_builder_init(&ctx->bindings, base);
}

void search_context_init_owned(SearchContext *ctx, Bindings *owned,
                               Arena *scratch_arena) {
    ctx->scratch_arena = scratch_arena;
    ctx->owns_scratch_arena = false;
    if (!ctx->scratch_arena) {
        arena_init(&ctx->owned_scratch_arena);
        arena_set_runtime_kind(&ctx->owned_scratch_arena,
                               CETTA_ARENA_RUNTIME_KIND_SCRATCH);
        ctx->scratch_arena = &ctx->owned_scratch_arena;
        ctx->owns_scratch_arena = true;
    }
    bindings_builder_init_owned(&ctx->bindings, owned);
}

void search_context_free(SearchContext *ctx) {
    bindings_builder_free(&ctx->bindings);
    if (ctx->owns_scratch_arena) {
        arena_free(&ctx->owned_scratch_arena);
        ctx->scratch_arena = NULL;
        ctx->owns_scratch_arena = false;
    }
}

ChoicePoint search_context_save(SearchContext *ctx) {
    ChoicePoint point = {
        .bindings_mark = bindings_builder_save(&ctx->bindings),
        .has_scratch_mark = ctx->scratch_arena != NULL,
    };
    if (point.has_scratch_mark)
        point.scratch_mark = arena_mark(ctx->scratch_arena);
    return point;
}

void search_context_rollback(SearchContext *ctx, ChoicePoint point) {
    bindings_builder_rollback(&ctx->bindings, point.bindings_mark);
    if (point.has_scratch_mark && ctx->scratch_arena)
        arena_reset(ctx->scratch_arena, point.scratch_mark);
}

Arena *search_context_scratch(SearchContext *ctx) {
    return ctx->scratch_arena;
}

BindingsBuilder *search_context_builder(SearchContext *ctx) {
    return &ctx->bindings;
}

const Bindings *search_context_bindings(const SearchContext *ctx) {
    return bindings_builder_bindings(&ctx->bindings);
}

void search_context_take(SearchContext *ctx, Bindings *out) {
    bindings_builder_take(&ctx->bindings, out);
}
