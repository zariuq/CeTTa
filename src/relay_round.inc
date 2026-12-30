/* Every face of a proposed round has to commute, not only the pairs
 * at the original state. Each coordinate is one distinct live grant.
 * The enumeration uses local bit positions; report zero-based member
 * indices, not a machine encoding or the handles themselves. */
static Atom *relay_blocked_edge(Arena *a, const char *why, size_t prior, unsigned index) {
    Atom **xs = arena_alloc(a, (1 + (size_t)__builtin_popcountll(prior)) * sizeof *xs);
    if (!xs) return NULL;
    CettaExprLen n = 0;
    xs[n++] = atom_symbol(a, "After");
    for (; prior; prior &= prior - 1) xs[n++] = atom_int(a, __builtin_ctzll(prior));
    for (CettaExprIndex i = 0; i < n; ++i) if (!xs[i]) return NULL;
    Atom *steps = atom_expr(a, xs, n);
    Atom *failed = atom_expr2(a, atom_symbol(a, "Event"), atom_int(a, index));
    return steps && failed ? atom_expr3(a, atom_symbol(a, why), steps, failed) : NULL;
}

static Atom *relay_cube(TmMachine *m, Space *space, RelayGrant **grants, Atom *members, uint64_t limit) {
    if (!relay_guest_allowed(m)) return NULL;
    Arena *a = &m->arena;
    CettaExprLen n = members->expr.len;
    if (n >= sizeof(size_t) * 8 || ((size_t)1 << (n - 1)) > limit / n)
        return atom_symbol(a, "edge-budget");
    size_t faces = (size_t)1 << n;
    if (faces > SIZE_MAX / sizeof(Atom *)) return atom_symbol(a, "outside-fragment");
    SpaceReadToken version = space_read_token(space);
    Atom **states = work(m, sizeof *states);
    if (!states) return NULL;
    size_t capacity = 1;
    states[0] = relay_facts(m, space);
    if (!states[0]) return NULL;
    Arena scratch;
    if (!arena_try_init_detached(&scratch)) return NULL;
    Atom *answer = NULL;
    uint64_t cost = 0;
    for (size_t cut = 1; cut < faces; ++cut) {
        if (cut == capacity) {
            /* Grow only for subsets actually reached. A conflict at an
             * early cut should not allocate an exponential table. */
            Atom **grown = work(m, 2 * capacity * sizeof *states);
            if (!grown) goto done;
            memcpy(grown, states, capacity * sizeof *states);
            states = grown;
            capacity *= 2;
        }
        Atom *representative = NULL;
        for (size_t remaining = cut; remaining; remaining &= remaining - 1) {
            if (eval_native_interrupted()) {
                m->episode.completion = tm_capacity_failed() ?
                    CETTA_EVAL_INCOMPLETE_CAPACITY : CETTA_EVAL_INCOMPLETE_CANCELLED;
                goto done;
            }
            size_t bit = remaining & (~remaining + 1);
            unsigned i = (unsigned)__builtin_ctzll(bit);
            CettaExprLen count;
            ArenaMark mark = arena_mark(&scratch);
            Atom *rows = relay_step(m, &scratch, grants[i], states[cut ^ bit], &count);
            ++cost;
            if (!rows) goto done;
            if (count != 1) {
                if (!count && !tm_named(rows, "no-match"))
                    answer = atom_deep_copy(a, rows);
                else answer = relay_blocked_edge(a, count ? "Ambiguous" : "Disabled", cut ^ bit, i);
                goto done;
            }
            Atom *next = rows->expr.elems[1];
            if (!representative) {
                representative = atom_deep_copy(a, next);
                if (!representative) goto done;
            } else if (!atom_eq(representative, next)) {
                answer = relay_blocked_edge(a, "Disagreement", cut ^ bit, i);
                goto done;
            }
            arena_reset(&scratch, mark);
        }
        if (cut + 1 == faces) {
            Atom *view = relay_project(m, representative, grants, n);
            Atom *receipt = view ? atom_expr3(a, atom_symbol(a, "Round"),
                                               atom_int(a, (int64_t)cost), view) : NULL;
            if (receipt) answer = relay_transition(m, version, 0, representative, members, receipt);
        } else {
            states[cut] = atom_expr(a, representative->expr.elems + 1, representative->expr.len - 1);
            if (!states[cut]) goto done;
        }
    }
done:
    arena_free(&scratch);
    return answer;
}

#include "relay_resources.inc"

/* Joint checks all serializations; Together checks one simultaneous
 * selection. They have disjoint grant kinds and share the live gate. */
static Atom *relay_joint(TmMachine *m, TmBranch *b, Atom *request, Atom *ticket, bool recheck) {
    Arena *a = &m->arena;
    Atom **xs = request->expr.elems;
    bool simultaneous = relay_tagged(request, "Together");
    if (request->expr.len < 3) return atom_symbol(a, "invalid-round");
    bool cover = !simultaneous && relay_tagged(xs[1], "cover") && xs[1]->expr.len == 2;
    Atom *budget = cover ? xs[1]->expr.elems[1] : xs[1];
    if (!simultaneous && (budget->kind != ATOM_GROUNDED ||
        budget->ground.gkind != GV_INT || budget->ground.ival < 0))
        return atom_symbol(a, "invalid-round");
    CettaExprIndex first = simultaneous ? 1 : 2;
    CettaExprLen n = request->expr.len - first;
    if (n > SIZE_MAX / sizeof(RelayGrant *)) return NULL;
    RelayGrant **grants = work(m, n * sizeof *grants);
    if (!grants) return NULL;
    RelayWorld *world = NULL;
    RelayGrant *revoked = NULL;
    for (CettaExprIndex i = 0; i < n; ++i) {
        RelayGrant *g = cetta_native_handle_get_owned(m->context, xs[i + first], relay_grant_kind);
        RelayWorld *source = g ? relay_world(m, g->owner) : NULL;
        if (!source || (world && world != source) ||
            !relay_tagged(g->rule, simultaneous ? "Participant" : "Transform"))
            return atom_symbol(a, "unauthorized");
        if (g->revoked && !revoked) revoked = g;
        for (CettaExprIndex j = 0; j < i; ++j)
            if (grants[j] == g) return atom_symbol(a, "duplicate-grant");
        world = source;
        grants[i] = g;
    }
    Atom *members = atom_expr(a, xs + first, n);
    if (!members) return NULL;
    if (!ticket) {
        if (revoked) return relay_refuse(m, world, NULL, revoked->withdrawn, "revoked");
        for (CettaExprIndex i = 0; i < n; ++i)
            if (!relay_grant_current(m->space, grants[i]))
                return relay_refuse(m, world, NULL, 0, "changed-theory");
        Atom *answer = simultaneous ? relay_together(m, b, world, grants, members, NULL) :
            (cover ? relay_cover : relay_cube)(m, world->space, grants, members,
                                              (uint64_t)budget->ground.ival);
        if (m->episode.completion != CETTA_EVAL_COMPLETE || m->error || m->active != b) return answer;
        return relay_record_offers(m, world->history, grants, n, answer);
    }
    RelayProposal *p = cetta_native_handle_get_owned(m->context, ticket, relay_proposal_kind);
    return relay_commit(m, world, p, 0, members, grants, n, recheck ? b : NULL);
}
