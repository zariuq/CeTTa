#include "library_work.h"
#include "eval.h"
#include "fallible_alloc.h"
#include "native_handle.h"
#include "shared_transition.h"
#include "space.h"
#include <inttypes.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef enum {
    WORK_EPOCH_PENDING,
    WORK_EPOCH_PUBLISHED,
    WORK_EPOCH_ABANDONED,
} WorkEpochState;

struct CettaWorkCommitEpoch {
    atomic_uint references;
    _Atomic WorkEpochState state;
    SpaceReadToken after;
};

static const char commit_epoch_kind[] = "work-commit-epoch";

void cetta_work_commit_epoch_retain(CettaWorkCommitEpoch *receipt) {
    atomic_fetch_add_explicit(&receipt->references, 1u, memory_order_relaxed);
}

void cetta_work_commit_epoch_release(CettaWorkCommitEpoch *receipt) {
    if (atomic_fetch_sub_explicit(&receipt->references, 1u, memory_order_acq_rel) == 1u)
        free(receipt);
}

static void release_commit_epoch(void *receipt) {
    cetta_work_commit_epoch_release(receipt);
}

void cetta_work_commit_epoch_publish(CettaWorkCommitEpoch *receipt, SpaceReadToken after) {
    receipt->after = (SpaceReadToken){.instance_id = after.instance_id,
        .revision = after.revision, .base_dependency_epoch = after.base_dependency_epoch};
    atomic_store_explicit(&receipt->state, WORK_EPOCH_PUBLISHED, memory_order_release);
}

void cetta_work_commit_epoch_abandon(CettaWorkCommitEpoch *receipt) {
    WorkEpochState pending = WORK_EPOCH_PENDING;
    atomic_compare_exchange_strong_explicit(&receipt->state, &pending, WORK_EPOCH_ABANDONED,
        memory_order_release, memory_order_relaxed);
}

static Atom *work_fault(Arena *arena, const char *reason) {
    return atom_expr2(arena, atom_symbol(arena, "Work:Fault"), atom_symbol(arena, reason));
}

static bool source_field_equal(Atom *field, const char *text) {
    size_t length = strlen(text);
    return field && field->kind == ATOM_GROUNDED && field->ground.gkind == GV_STRING &&
           atom_string_len(field) == length && !memcmp(field->ground.sval, text, length);
}

static Space *source_space(Arena *arena, Space *self, Atom *reference, const char **fault) {
    if (reference && reference->kind == ATOM_SYMBOL && eval_current_registry) {
        if (atom_is_symbol(reference, "&self") && self) reference = atom_space(arena, self);
        else {
            Registry *registry = eval_current_registry();
            if (registry) reference = registry_lookup_id(registry, atom_symbol_current_id(reference));
        }
    }
    if (!reference || reference->kind != ATOM_GROUNDED ||
        reference->ground.gkind != GV_SPACE) {
        *fault = "InvalidSource";
        return NULL;
    }
    Space *source = eval_observe_space_read
        ? eval_observe_space_read(reference->ground.ptr)
        : eval_resolve_space_read ? eval_resolve_space_read(reference->ground.ptr) : NULL;
    if (!source) *fault = "ClosedSource";
    return source;
}

static bool source_matches(SpaceReadToken read, Atom *expected) {
    char identity[32], revision[32], dependencies[32];
    snprintf(identity, sizeof(identity), "%" PRIu64, read.instance_id);
    snprintf(revision, sizeof(revision), "%" PRIu64, read.revision);
    snprintf(dependencies, sizeof(dependencies), "%" PRIu64, read.base_dependency_epoch);
    return source_field_equal(expected->expr.elems[1], identity) &&
           source_field_equal(expected->expr.elems[2], revision) &&
           source_field_equal(expected->expr.elems[3], dependencies);
}

/* Epochs retain complete decimal uint64 fields. Validation never allocates
 * another epoch, and a receipt uses the same representation after commit. */
static Atom *source_epoch(Arena *arena, SpaceReadToken read, Atom *expected) {
    while (atom_prime_held_is(expected)) expected = atom_prime_held_payload(expected);
    if (!read.instance_id) return work_fault(arena, "ClosedSource");
    if (read.base_dependency_epoch == UINT64_MAX) return work_fault(arena, "UnsupportedSourceView");
    if (expected) {
        if (expected->kind != ATOM_EXPR || expected->expr.len != 4u ||
            !atom_is_symbol(expected->expr.elems[0], "Work:SourceEpoch"))
            return work_fault(arena, "InvalidSourceEpoch");
        return atom_symbol(arena, source_matches(read, expected) ? "Work:Current" : "Work:Changed");
    }
    char identity[32], revision[32], dependencies[32];
    snprintf(identity, sizeof(identity), "%" PRIu64, read.instance_id);
    snprintf(revision, sizeof(revision), "%" PRIu64, read.revision);
    snprintf(dependencies, sizeof(dependencies), "%" PRIu64, read.base_dependency_epoch);
    Atom *fields[] = {atom_symbol(arena, "Work:SourceEpoch"),
        atom_string(arena, identity), atom_string(arena, revision), atom_string(arena, dependencies)};
    return atom_expr(arena, fields, 4u);
}

/* A wait is a versioned read. The token and its owner travel in the
 * delay service together. An edit is a reason to run the original
 * question again, never evidence that its condition now holds. */
Atom *cetta_work_observe_source(Arena *arena, SpaceReadToken version, Atom *expected, Atom *owner,
                                Atom *guard, CettaDelayService **wait) {
    Atom *answer = source_epoch(arena, version, expected);
    if (!wait || !answer || !atom_is_symbol(answer, "Work:Current")) return answer;
    Atom *space = atom_space(arena, (Space *)version.space);
    /* A private store can belong to a separate native owner. Keep its
     * lifetime through the check without returning its mutable handle. */
    Atom *fields[] = {space, expected, owner, guard};
    Atom *condition = space && owner ? atom_expr(arena, fields, guard ? 4 : 3) : NULL;
    CettaDelayService *service = condition ? cetta_delay_service_new() : NULL;
    if (!service || !cetta_delay_suspend(service, 0, CETTA_DELAY_CLIENT_SPACE,
                                         condition, NULL, 0, false)) {
        cetta_delay_service_free(service);
        return NULL;
    }
    cetta_delay_commit(service);
    *wait = service;
    return answer;
}

typedef struct {
    CettaWorkGuardCurrent current;
    void *context;
} SourceVisit;

static bool source_still_current(void *context, const CettaDelayGoal *goal) {
    if (goal->client != CETTA_DELAY_CLIENT_SPACE) return true;
    Atom *condition = goal->goal;
    if (!condition || condition->kind != ATOM_EXPR ||
        (condition->expr.len != 3 && condition->expr.len != 4) ||
        condition->expr.elems[0]->kind != ATOM_GROUNDED ||
        condition->expr.elems[0]->ground.gkind != GV_SPACE ||
        condition->expr.elems[1]->kind != ATOM_EXPR || condition->expr.elems[1]->expr.len != 4)
        return false;
    if (condition->expr.len == 4) {
        const SourceVisit *visit = context;
        if (!visit->current || !visit->current(visit->context, condition->expr.elems[2],
                                               condition->expr.elems[3])) return false;
    }
    Space *space = condition->expr.elems[0]->ground.ptr;
    CETTA_SCOPED_SPACE_READ(transition, space);
    return source_matches(space_read_token(space), condition->expr.elems[1]);
}

bool cetta_work_source_changed(const CettaDelayService *service, CettaWorkGuardCurrent current,
                               void *context) {
    SourceVisit visit = {current, context};
    return !cetta_delay_visit_live(service, source_still_current, &visit);
}

static Atom *source_view(Arena *arena, Space *self, Atom *reference, Atom *expected, bool require) {
    const char *fault = NULL;
    Space *source = source_space(arena, self, reference, &fault);
    if (!source) return work_fault(arena, fault);
    CETTA_SCOPED_SPACE_READ(transition, source);
    SpaceReadToken read = space_read_token(source);
    if (require && (!eval_transaction_require_source || !eval_transaction_require_source(source, &read)))
        return work_fault(arena, "MissingTransactionSource");
    return source_epoch(arena, read, expected);
}

static Atom *request_commit_epoch(struct CettaLibraryContext *ctx, Arena *arena, Space *self,
                                 Atom *reference, Atom *expected) {
    const char *fault = NULL;
    Space *space = source_space(arena, self, reference, &fault);
    if (!space) return work_fault(arena, fault);
    CETTA_SCOPED_SPACE_READ(transition, space);
    SpaceReadToken before;
    if (!eval_transaction_require_source || !eval_transaction_commit_epoch ||
        !eval_transaction_require_source(space, &before))
        return work_fault(arena, "MissingTransactionSource");
    Atom *status = source_epoch(arena, before, expected);
    if (!atom_is_symbol(status, "Work:Current")) return status;

    CettaWorkCommitEpoch *receipt = cetta_fallible_calloc(1u, sizeof(*receipt));
    if (!receipt) return work_fault(arena, "CommitEpochCapacity");
    atomic_init(&receipt->references, 1u);
    atomic_init(&receipt->state, WORK_EPOCH_PENDING);
    uint64_t id;
    if (!cetta_native_handle_alloc_sized(ctx, commit_epoch_kind, receipt,
                                         release_commit_epoch, sizeof(*receipt), &id)) {
        cetta_work_commit_epoch_release(receipt);
        return work_fault(arena, "CommitEpochCapacity");
    }
    (void)cetta_native_handle_set_turn(ctx, commit_epoch_kind, id, NULL);
    Atom *handle = cetta_native_handle_owned_atom(ctx, arena, commit_epoch_kind, id);
    if (!handle) {
        cetta_native_handle_close(ctx, commit_epoch_kind, id);
        return work_fault(arena, "CommitEpochCapacity");
    }
    CettaWorkCommitEpochRequest requested = eval_transaction_commit_epoch(space, receipt);
    if (requested != CETTA_WORK_COMMIT_EPOCH_REGISTERED) {
        cetta_native_handle_close(ctx, commit_epoch_kind, id);
        return work_fault(arena, requested == CETTA_WORK_COMMIT_EPOCH_CAPACITY ?
            "CommitEpochCapacity" : "CommitEpochScope");
    }
    return atom_expr2(arena, atom_symbol(arena, "Work:CommitEpoch"), handle);
}

typedef struct {
    WorkEpochState state;
    SpaceReadToken after;
} WorkEpochSnapshot;

static void read_commit_epoch(const void *payload, void *output) {
    const CettaWorkCommitEpoch *receipt = payload;
    WorkEpochSnapshot *snapshot = output;
    snapshot->state = atomic_load_explicit(&receipt->state, memory_order_acquire);
    if (snapshot->state == WORK_EPOCH_PUBLISHED) snapshot->after = receipt->after;
}

static Atom *committed_epoch(struct CettaLibraryContext *ctx, Arena *arena, Atom *handle) {
    WorkEpochSnapshot snapshot;
    if (!cetta_native_handle_read_owned(ctx, handle, commit_epoch_kind, read_commit_epoch, &snapshot))
        return work_fault(arena, "InvalidCommitEpoch");
    if (snapshot.state == WORK_EPOCH_PENDING) return atom_symbol(arena, "Work:Pending");
    if (snapshot.state == WORK_EPOCH_ABANDONED) return atom_symbol(arena, "Work:Abandoned");
    return source_epoch(arena, snapshot.after, NULL);
}

bool cetta_work_module_call(struct CettaLibraryContext *context, struct Space *space,
        Arena *arena, Atom *head, Atom **args, uint32_t count, CettaCallOutcome *out) {
    if (!head || head->kind != ATOM_SYMBOL) return false;
    const char *name = atom_name_cstr(head);
    if (!strcmp(name, "work:source-epoch") && count == 1u) {
        *out = cetta_call_completed_value(source_view(arena, space, args[0], NULL, false));
        return true;
    }
    if (!strcmp(name, "work:source-status") && count == 2u) {
        Atom *expected = args[1];
        bool require = expected && expected->kind == ATOM_EXPR && expected->expr.len == 2u &&
                       atom_is_symbol(expected->expr.elems[0], "Work:Require");
        if (require) expected = expected->expr.elems[1];
        *out = cetta_call_completed_value(source_view(arena, space, args[0], expected, require));
        return true;
    }
    if (!strcmp(name, "work:source-after-commit") && count == 2u) {
        *out = cetta_call_completed_value(request_commit_epoch(context, arena, space, args[0], args[1]));
        return true;
    }
    if (!strcmp(name, "work:committed-epoch") && count == 1u) {
        *out = cetta_call_completed_value(committed_epoch(context, arena, args[0]));
        return true;
    }
    if (strcmp(name, "work:epoch") || count != 1u) return false;
    Atom *epoch = eval_current_work_epoch(arena, args[0]);
    if (!epoch) epoch = atom_expr2(arena, atom_symbol(arena, "Work:Fault"), atom_symbol(arena, "Released"));
    *out = cetta_call_completed_value(epoch);
    return true;
}
