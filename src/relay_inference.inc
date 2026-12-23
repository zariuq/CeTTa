/* Relative derivability. No operation here adds to the catalog of
 * trusted authorities. The checker borrows the theory's own copy, and
 * the article is retained independently of the source of the proposal. */
#include "inference_checker.h"

static const char relay_theory_kind[] = "relay-presentation";
static const char relay_derive_kind[] = "relay-derivation";

typedef struct {
    Arena arena;
    Atom *source;
    CettaInferenceChecker *checker;
} RelayTheory;

typedef struct {
    Arena arena;
    uint64_t issuer;
    Atom *claim, *article;
    CettaInferenceReplayStats stats;
} RelayDerivation;

static void relay_free_theory(void *ptr) {
    RelayTheory *t = ptr;
    cetta_inference_checker_destroy(t->checker);
    arena_free(&t->arena);
    free(t);
}

static void relay_free_derivation(void *ptr) {
    RelayDerivation *d = ptr;
    arena_free(&d->arena);
    free(d);
}

static Atom *relay_admit_theory(TmMachine *m, Atom *source) {
    Arena *a = &m->arena;
    if (!relay_tagged(source, "GInferenceLanguageV1") || atom_has_vars(source) ||
        !relay_portable(source))
        return atom_symbol(a, "invalid-presentation");
    RelayTheory *t = calloc(1, sizeof *t);
    if (!t || !arena_try_init_detached(&t->arena)) { free(t); return NULL; }
    t->source = atom_deep_copy(&t->arena, source);
    if (!t->source) { relay_free_theory(t); return NULL; }
    CettaInferenceStatus status = cetta_inference_checker_create(
        t->source, &t->checker, NULL, 0);
    if (status != CETTA_INFERENCE_OK) {
        relay_free_theory(t);
        return atom_symbol(a, cetta_inference_status_name(status));
    }
    return relay_publish(m, relay_theory_kind, t, relay_free_theory);
}

static Atom *relay_save_derivation(TmMachine *m, uint64_t issuer,
        Atom *claim, Atom *article, CettaInferenceReplayStats stats) {
    RelayDerivation *d = calloc(1, sizeof *d);
    if (!d || !arena_try_init_detached(&d->arena)) { free(d); return NULL; }
    d->issuer = issuer;
    d->stats = stats;
    d->claim = atom_deep_copy(&d->arena, claim);
    d->article = atom_deep_copy(&d->arena, article);
    if (!d->claim || !d->article) { relay_free_derivation(d); return NULL; }
    return relay_publish(m, relay_derive_kind, d, relay_free_derivation);
}

static Atom *relay_replay_stats(Arena *a, const char *tag, CettaInferenceReplayStats stats) {
    Atom *work = atom_int(a, (int64_t)stats.nodes);
    Atom *depth = atom_int(a, (int64_t)stats.max_depth_observed);
    return work && depth ? atom_expr3(a, atom_symbol(a, tag), work, depth) : NULL;
}

static Atom *relay_local_proof(TmMachine *m, const RelayTheory *theory, uint64_t issuer,
        Atom *goal, Atom *proof, Atom *budget, bool seal) {
    Arena *a = &m->arena;
    if (atom_has_vars(goal) || atom_has_vars(proof) ||
        !relay_portable(goal) || !relay_portable(proof))
        return atom_symbol(a, "expected-closed-article");
    CettaInferenceReplayLimits limit = {.max_nodes = SIZE_MAX, .max_depth = SIZE_MAX};
    if (budget) {
        if (budget->kind != ATOM_GROUNDED || budget->ground.gkind != GV_INT ||
            budget->ground.ival < 0 || (uint64_t)budget->ground.ival > SIZE_MAX)
            return atom_symbol(a, "invalid-budget");
        limit.max_nodes = (size_t)budget->ground.ival;
        if (!limit.max_nodes) return relay_replay_stats(a, "Incomplete", (CettaInferenceReplayStats){0});
    }
    if (m->episode.budget_limited && m->episode.budget_remaining < limit.max_nodes) {
        if (!m->episode.budget_remaining) {
            (void)cetta_eval_episode_step(&m->episode, 1);
            return NULL;
        }
        limit.max_nodes = (size_t)m->episode.budget_remaining;
    }
    CettaInferenceReplayStats stats = {0};
    CettaInferenceStatus status = relay_tagged(proof, "GProofDAG") ?
        cetta_inference_checker_check_dag_article(theory->checker, goal, proof,
                                                  limit, &stats, a, NULL, 0) :
        cetta_inference_checker_check_raw_proof(theory->checker, goal, proof,
                                                limit, &stats, a, NULL, 0);
    if (!cetta_eval_episode_step(&m->episode, stats.nodes)) return NULL;
    if (status == CETTA_INFERENCE_RESOURCE_LIMIT)
        return relay_replay_stats(a, "Incomplete", stats);
    if (status != CETTA_INFERENCE_OK)
        return atom_expr2(a, atom_symbol(a, "Rejected"),
            atom_symbol(a, cetta_inference_status_name(status)));
    if (!seal) return relay_replay_stats(a, "Accepted", stats);
    return relay_save_derivation(m, issuer, goal, proof, stats);
}

static bool relay_inference_call(TmMachine *m, TmBranch *b, Atom *call, bool *handled) {
    Atom **xs = call->expr.elems;
    CettaExprLen n = call->expr.len;
    if (n < 2 || xs[0]->kind != ATOM_SYMBOL) return true;
    bool admit = n == 2 && tm_named(xs[0], "inference:admit");
    bool inspect = n == 2 && tm_named(xs[0], "inference:source");
    bool article = n == 2 && tm_named(xs[0], "inference:article");
    bool cost = n == 2 && tm_named(xs[0], "inference:work");
    bool conclusion = n == 3 && tm_named(xs[0], "inference:conclusion");
    bool check = (n == 4 || n == 5) && tm_named(xs[0], "inference:check");
    bool seal = (n == 4 || n == 5) && tm_named(xs[0], "inference:prove");
    if (!admit && !inspect && !article && !cost && !conclusion && !check && !seal)
        return true;
    *handled = true;
    if ((admit || seal) && (m->transaction || m->read_only || b->collector->caller)) {
        raise_error(m, call, "ReadOnlyEffect");
        return true;
    }
    if (admit && !relay_guest_allowed(m)) return true;
    Arena *a = &m->arena;
    Atom *answer = NULL;
    if (admit) answer = relay_admit_theory(m, xs[1]);
    else if (article || cost) {
        RelayDerivation *d = cetta_native_handle_get_owned(m->context, relay_derive_kind, xs[1]);
        if (!d) answer = atom_symbol(a, "not-derivation");
        else answer = cost ? relay_replay_stats(a, "Work", d->stats) : atom_deep_copy(a, d->article);
    } else {
        uint64_t issuer;
        RelayTheory *t = cetta_native_handle_get_owned(m->context, relay_theory_kind, xs[1]);
        if (!t || !cetta_native_handle_arg(xs[1], relay_theory_kind, &issuer))
            answer = atom_symbol(a, "not-presentation");
        else if (inspect) answer = atom_deep_copy(a, t->source);
        else if (conclusion) {
            RelayDerivation *d = cetta_native_handle_get_owned(m->context, relay_derive_kind, xs[2]);
            if (!d) answer = atom_symbol(a, "not-derivation");
            else if (d->issuer != issuer) answer = atom_symbol(a, "different-presentation");
            else answer = atom_deep_copy(a, d->claim);
        } else answer = relay_local_proof(m, t, issuer, xs[2], xs[3], n == 5 ? xs[4] : NULL, seal);
    }
    if (!answer) return m->episode.completion != CETTA_EVAL_COMPLETE;
    b->code = NULL;
    b->value = answer;
    return true;
}
