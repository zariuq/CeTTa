/* Canonical runs over independent selections
 * ------------------------------------------------------------
 * A closed program whose outputs cannot reach any input or guard
 * never gains a new match through one of these steps. Check that the
 * selected takes are single-copy and pairwise disjoint, and that no
 * read touches them. A step then removes just itself from the list of
 * available choices. Equal net size lets us sort this list by the change
 * alone. Every step still spends its unit, emits its state and can stop
 * at the budget. See Machines.Cursor.ScheduledChanges.canonical_wave.
 *
 * The ordinary planner supplies every match. No port order or tag is a
 * statement of independence by itself. A refused batch leaves the entry
 * store untouched for ordinary exploration. */

typedef struct {
    size_t start, length;
    uint32_t member;
} RunChange;

static bool isolated_heads(Explorer *x) {
    occurrences_clear(&x->read);
    int64_t change = 0;
    for (uint32_t j = 0; j < x->program.rules; ++j) {
        TcStoredRule r = rule_at(&x->program, j);
        if (!r.takes) return false;
        int64_t net = (int64_t)r.makes - r.takes;
        if (j && net != change) return false;
        change = net;
        for (uint32_t i = 0; i < r.takes + r.reads; ++i) {
            uint32_t head = 0, length = 0;
            place_of_atom(x->terms, pattern_at(&x->program, &r, i), &head, &length);
            if (!head || !length) return false;
            Occurrence shape = occurrence(head, length);
            if (!occurrences_count(&x->read, shape) && !occurrences_add(&x->read, shape, 1))
                return false;
        }
    }
    for (uint32_t j = 0; j < x->program.rules; ++j) {
        TcStoredRule t = rule_at(&x->program, j);
        for (uint32_t m = 0; m < t.makes; ++m) {
            uint32_t head = 0, width = 0;
            place_of_atom(x->terms, make_at(&x->program, &t, m), &head, &width);
            if (!head || !width || occurrences_count(&x->read, occurrence(head, width)))
                return false;
        }
    }
    return true;
}

/* A decrease is written as -1 in unsigned arithmetic, as in state_change.
 * A row with several identical occurrences needs the ordinary run, where
 * a later copy may enable this very same match again. */
static bool wave_changes(Explorer *x, RunChange *choices) {
    occurrences_clear(&x->taken);
    occurrences_clear(&x->read);
    size_t produced = 0;
    x->changes = 0;
    for (uint32_t i = 0; i < x->members; ++i) {
        TcMember m = member_at(x, i);
        if (m.successor != i) return false;
        TcStoredRule r = rule_at(&x->program, m.rule);
        size_t start = x->changes;
        for (uint32_t k = 0; k < r.takes + r.reads; ++k) {
            Occurrence o = selection_at(x, m.start + k);
            TcTerm atom = occurrence_atom(o);
            if (occurrences_count(&x->taken, o)) return false;
            if (k >= r.takes) {
                if (!occurrences_count(&x->read, o) && !occurrences_add(&x->read, o, 1)) return false;
                continue;
            }
            uint32_t run = run_of_atom(&x->places, x->terms, atom, false);
            if (run == UINT32_MAX || trie_get(&x->trie, x->view.atoms, map_key(run, atom)) != 1 ||
                occurrences_count(&x->read, o) || !occurrences_add(&x->taken, o, 1))
                return false;
            if (!tc_push_u32(realloc, &x->change, &x->changes, &x->change_cap, atom) ||
                !tc_push_u32(realloc, &x->change, &x->changes, &x->change_cap, UINT32_MAX))
                return false;
        }
        if (produced > x->next_len || x->next_len - produced < r.makes) return false;
        for (uint32_t j = 0; j < r.makes; ++j) {
            TcTerm atom = x->next[produced + j];
            if (!tc_ground(x->terms, atom) ||
                !tc_push_u32(realloc, &x->change, &x->changes, &x->change_cap, atom) ||
                !tc_push_u32(realloc, &x->change, &x->changes, &x->change_cap, 1u))
                return false;
        }
        if (!changes_merge_from(x, start/2)) return false;
        choices[i] = (RunChange){start, (x->changes - start)/2, i};
        produced += r.makes;
    }
    return produced == x->next_len;
}

static bool wave_order(const Explorer *x, RunChange *steps, RunChange *tmp) {
    size_t n = x->members;
    for (size_t w = 1; w < n; w *= 2) {
        for (size_t lo = 0; lo < n; lo += w*2) {
            size_t mid = lo + w < n ? lo + w : n;
            size_t end = mid + w < n ? mid + w : n;
            size_t i = lo, j = mid;
            for (size_t k = lo; k < end; ++k) {
                int cmp = 0;
                if (i < mid && j < end && !delta_order(x->terms, x->change, steps[i].start,
                    steps[i].length, steps[j].start, steps[j].length, &cmp)) return false;
                tmp[k] = j == end || (i < mid && cmp <= 0) ? steps[i++] : steps[j++];
            }
        }
        memcpy(steps, tmp, n * sizeof(*steps));
    }
    return true;
}

/* Physical order of a ground outcome (store_atoms). This is only
 * its layout. Priority is the separate structural order above. */
static bool comes_before(const TcTerms *terms, TcTerm a, TcTerm b) {
    uint32_t ah = 0, bh = 0, aw = 0, bw = 0;
    place_of_atom(terms, a, &ah, &aw);
    place_of_atom(terms, b, &bh, &bw);
    return ah != bh ? ah < bh : aw != bw ? aw < bw : a < b;
}

/* The source is in the preceding outcome and ends at or before dest. */
static void wave_copy_interval(TcTerm *pool, size_t dest, size_t from, size_t length) {
    for (size_t i = 0; i < length; ++i) pool[dest+i] = pool[from+i];
}

/* Once the order is fixed there are no further probes in the run.
 * Keep just the ordered output lists. Merge the changes into the
 * previous list, copying unchanged intervals in one operation. */
static bool wave_publish(Explorer *x, TcOutcomes *o, RunChange choice) {
    TcMember m = member_at(x, choice.member);
    TcStoredRule rule = rule_at(&x->program, m.rule);
    if (!o->outcomes || !o->size || !x->change) return false;
    size_t n = o->size[o->outcomes-1], base = o->atoms;
    if (n < rule.takes || n > base || base > UINT32_MAX) return false;
    size_t size = n - rule.takes + rule.makes;
    if (size > UINT32_MAX - base || !reserve(&o->atom, &o->atom_cap, base + size) ||
        !o->atom) return false;
    size_t from = base - n, begin = from, dest = base, end = base + size;
    size_t limit = choice.start + 2 * choice.length;
    for (size_t i = choice.start + 2; i < limit; i += 2)
        for (size_t j = i; j > choice.start &&
             comes_before(x->terms, x->change[j], x->change[j-2]); j -= 2) {
            uint32_t term = x->change[j], change = x->change[j+1];
            x->change[j] = x->change[j-2]; x->change[j+1] = x->change[j-1];
            x->change[j-2] = term; x->change[j-1] = change;
        }
    for (size_t i = choice.start; i < limit; i += 2) {
        TcTerm atom = x->change[i];
        uint32_t change = x->change[i+1];
        size_t hi = base;
        while (begin < hi) {
            size_t mid = begin + (hi - begin) / 2;
            if (comes_before(x->terms, o->atom[mid], atom)) begin = mid + 1;
            else hi = mid;
        }
        size_t same = begin - from;
        if (same > end - dest) return false;
        wave_copy_interval(o->atom, dest, from, same);
        dest += same;
        from = begin;
        if (change == UINT32_MAX) {
            if (begin == base || o->atom[begin] != atom) return false;
            from = ++begin;
        } else {
            if (change > end - dest) return false;
            for (uint32_t k = 0; k < change; ++k) o->atom[dest++] = atom;
        }
    }
    if (base - from != end - dest) return false;
    wave_copy_interval(o->atom, dest, from, base - from);
    if (!tc_push_u32(realloc, &o->start, &o->starts, &o->start_cap, (uint32_t)base) ||
        !tc_push_u32(realloc, &o->size, &o->sizes, &o->size_cap, (uint32_t)size))
        return false;
    if (o->edit) {
        for (size_t i = choice.start; i < limit; i += 2) {
            uint32_t change = x->change[i+1];
            int32_t count = change == UINT32_MAX ? -1 : (int32_t)change;
            o->edit[o->edits++] = (TcRunEdit){o->outcomes, x->change[i], count};
        }
    }
    o->atoms = end;
    ++o->outcomes;
    return true;
}

static bool wave_edit_room(TcRunEdit **edits, size_t count) {
    if (!count || count > SIZE_MAX / sizeof(TcRunEdit)) return false;
    TcRunEdit *entries = realloc(*edits, count * sizeof(*entries));
    if (!entries) return false;
    *edits = entries;
    return true;
}

/* The selection already belongs to this view. A conflict rules out a
 * wave but does not invalidate the selections. Materialize their ordinary
 * successors once. Equal term selections share their first product slice.
 * The canonical scheduler only inspects the set of successor states. */
static bool wave_successors(Explorer *x, Successors *out) {
    size_t from = 0;
    for (size_t i = 0; i < x->members; ++i) {
        TcMember m = member_at(x, i);
        if (m.successor < i) continue;
        TcStoredRule r = rule_at(&x->program, m.rule);
        if (m.successor != i || from > x->next_len || r.makes > x->next_len - from ||
            r.takes > x->pick_cap) return false;
        for (size_t j = 0; j < r.takes; ++j)
            x->pick[j] = selection_at(x, m.start + j);
        uint32_t child = successor_range(x, x->pick, r.takes, from, from + r.makes);
        if (child == UINT32_MAX || !add_successor_spelled(out, child, 0)) return false;
        from += r.makes;
    }
    return from == x->next_len;
}

/* Positive multiset runs
 * -----------------------
 * Cache the tuple and products of each resolved match. Its priority in
 * its size class is independent of the store, even when two matches use
 * the same atom. The order is the same slot index used by priority
 * spaces. A stale tuple can stay there until it reaches the front.
 * Each newly enabled tuple has a port at which the multiplicity rose,
 * so only these ports need a new search (Cursor.PositivePartners). */

#include "../mam/cetta_mam_slot_order.h"

static bool schedule_program(const Explorer *x, uint32_t q) {
    if (x->how.step != TC_STEP_ONE || x->how.schedule != RUN_SCHEDULE_CANONICAL) return false;
    TcState state = state_at(&x->states, q);
    return !state.looses && !state.spellings && state.size <= INT32_MAX && closed_changes(x);
}

typedef struct {
    size_t start, length, product;
    int64_t net;
} RunProposal;

typedef struct {
    CettaOrder order;
    RunProposal *proposal; size_t length, capacity, products;
    uint32_t *delta; size_t words, room;
} RunAgenda;

typedef struct {
    const TcTerms *terms;
    const RunProposal *entries; size_t length;
    const uint32_t *pool; size_t words;
} RunRanking;

static bool rank_proposals(void *ctx, uint32_t i, uint32_t j, int *out) {
    const RunRanking *rank = ctx;
    RunProposal a = rank->entries[i], b = rank->entries[j];
    if (a.net == b.net)
        return delta_order(rank->terms, rank->pool, a.start, a.length, b.start, b.length, out);
    *out = a.net < b.net ? -1 : 1;
    return true;
}

typedef struct {
    const RunProposal *entries; size_t length;
    int64_t net;
} RunGroup;

static bool past_group(void *ctx, uint32_t i, int *out) {
    const RunGroup *boundary = ctx;
    *out = boundary->entries[i].net > boundary->net ? 1 : -1;
    return true;
}

static bool offer_proposals(Explorer *x, RunAgenda *a) {
    if (x->members >= UINT32_MAX) return false;
    if (x->members > a->capacity) {
        size_t cap = a->capacity ? a->capacity : 16;
        while (cap < x->members) cap *= 2;
        RunProposal *next = realloc(a->proposal, cap * sizeof(*next));
        if (!next) return false;
        a->proposal = next;
        a->capacity = cap;
    }
    size_t first = a->length;
    for (size_t i = first; i < x->members; ++i) {
        TcMember m = member_at(x, i);
        TcStoredRule r = rule_at(&x->program, m.rule);
        if (m.successor != i || a->products > x->next_len ||
            r.makes > x->next_len - a->products) return false;
        x->changes = 0;
        for (uint32_t j = 0; j < r.takes + r.makes; ++j) {
            TcTerm atom = j < r.takes ? occurrence_atom(selection_at(x, m.start + j))
                                      : x->next[a->products + j - r.takes];
            if (!tc_ground(x->terms, atom) ||
                !tc_push_u32(realloc, &x->change, &x->changes, &x->change_cap, atom) ||
                !tc_push_u32(realloc, &x->change, &x->changes, &x->change_cap,
                             j < r.takes ? UINT32_MAX : 1u)) return false;
        }
        if (!changes_merge_from(x, 0)) return false;
        a->proposal[i] = (RunProposal){a->words, x->changes/2, a->products, (int64_t)r.makes - r.takes};
        for (size_t k = 0; k < x->changes; ++k)
            if (!tc_push_u32(realloc, &a->delta, &a->words, &a->room, x->change[k])) return false;
        a->products += r.makes;
        ++a->length;
    }
    if (a->products != x->next_len || !a->proposal) return false;
    if (!a->delta && !reserve(&a->delta, &a->room, 1)) return false;
    if (!a->delta) return false;
    RunRanking rank = {x->terms, a->proposal, a->length, a->delta, a->words};
    for (size_t i = first; i < x->members; ++i)
        if (!cetta_order_insert(&a->order, (uint32_t)i, rank_proposals, &rank)) return false;
    for (size_t i = 0; i < x->revivals; ++i) {
        uint32_t id = x->revive[i];
        if (!cetta_order_holds(&a->order, id) &&
            !cetta_order_insert(&a->order, id, rank_proposals, &rank)) return false;
    }
    x->revivals = 0;
    return true;
}

/* Repeated reads may share. Every take consumes a different copy.
 * A take and a read of one term require one additional copy. */
static bool proposal_live(const Explorer *x, uint32_t id) {
    TcMember m = member_at(x, id);
    TcStoredRule r = rule_at(&x->program, m.rule);
    for (uint32_t j = 0; j < r.takes + r.reads; ++j) {
        TcTerm a = occurrence_atom(selection_at(x, m.start + j));
        uint32_t need = 0;
        bool earlier = false, read = false;
        for (uint32_t i = 0; i < r.takes + r.reads; ++i) {
            if (occurrence_atom(selection_at(x, m.start + i)) != a) continue;
            if (i < j) { earlier = true; break; }
            if (i < r.takes) ++need;
            else read = true;
        }
        if (!earlier && state_count(x, x->at, a) < need + (read ? 1u : 0u)) return false;
    }
    return true;
}

/* Across size classes the first difference can be at the end of one
 * word. Test for a later atom in the smaller side only in that case.
 * The current outcome is already available in physical order. */
static bool proposal_has_later(const Explorer *x, const TcOutcomes *o, uint32_t id,
                               RunProposal choice, TcTerm pivot) {
    TcMember m = member_at(x, id);
    TcStoredRule r = rule_at(&x->program, m.rule);
    for (uint32_t i = 0; i < r.makes; ++i)
        if (term_order(x->terms, pivot, x->next[choice.product + i]) < 0) return true;
    for (size_t k = o->atoms; k > o->atoms - x->view.size;) {
        TcTerm atom = o->atom[--k];
        if (term_order(x->terms, pivot, atom) >= 0) continue;
        uint32_t removed = 0;
        for (uint32_t i = 0; i < r.takes; ++i)
            removed += occurrence_atom(selection_at(x, m.start + i)) == atom;
        if (!removed || state_count(x, x->at, atom) > removed) return true;
    }
    return false;
}

static bool proposal_best(const Explorer *x, const RunAgenda *a, const TcOutcomes *o,
                          uint32_t i, uint32_t j, uint32_t *out) {
    RunProposal left = a->proposal[i], right = a->proposal[j];
    DeltaComparison cmp = {0};
    if (!delta_compare(x->terms, a->delta, left.start, left.length, right.start, right.length, &cmp))
        return false;
    if (!cmp.order) { *out = i; return true; }
    uint32_t more = cmp.order < 0 ? i : j;
    uint32_t fewer = cmp.order < 0 ? j : i;
    /* If the deltas cross, the side with fewer copies at the first
     * difference has more of a later term. Otherwise check the suffix
     * explicitly (MultisetLexDelta.delta_lexLt_iff_of_min_diff_gt). */
    *out = cmp.crossed || proposal_has_later(x, o, fewer, a->proposal[fewer], cmp.pivot)
        ? more : fewer;
    return true;
}

static bool agenda_first(const Explorer *x, RunAgenda *a, const TcOutcomes *o,
                         uint32_t *out) {
    uint32_t best = CETTA_ORDER_NONE;
    uint32_t id = cetta_order_least(&a->order);
    while (id != CETTA_ORDER_NONE) {
        if (!proposal_live(x, id)) {
            uint32_t next = cetta_order_next(&a->order, id);
            cetta_order_remove(&a->order, id);
            id = next;
            continue;
        }
        if (best == CETTA_ORDER_NONE) best = id;
        else if (!proposal_best(x, a, o, best, id, &best)) return false;
        if (!a->proposal) return false;
        RunGroup group = {a->proposal, a->length, a->proposal[id].net};
        if (!cetta_order_lower_bound(&a->order, past_group, &group, &id)) return false;
    }
    *out = best;
    return true;
}

static bool retained_steps(Explorer *x, TcOutcomes *o, RunAgenda *a,
                           RunVisits *visits, bool *finished) {
    if (!delta_joins(x)) return false;
    for (;;) {
        if (!offer_proposals(x, a)) return false;
        uint32_t id = CETTA_ORDER_NONE;
        if (!agenda_first(x, a, o, &id)) return false;
        if (id == CETTA_ORDER_NONE) { *finished = true; return true; }
        if (!spend(x)) break;
        TcMember m = member_at(x, id);
        TcStoredRule r = rule_at(&x->program, m.rule);
        RunProposal choice = a->proposal[id];
        for (uint32_t i = 0; i < r.takes; ++i)
            x->pick[i] = selection_at(x, m.start + i);
        uint32_t child = successor_range(x, x->pick, r.takes, choice.product, choice.product + r.makes);
        if (child == UINT32_MAX) return false;
        int again = run_visit(visits, child, 0);
        if (again < 0) return false;
        if (again) { o->cyclic = true; *finished = true; return true; }
        if (!list_table_state(o, x, child, false, 0) || !view_state(x, child)) return false;
        /* Only strictly positive differences can make a new tuple
         * available. This includes an increase from one copy to two. */
        for (size_t k = 0; k < choice.length; ++k) {
            size_t pos = choice.start + 2*k;
            if (a->delta[pos+1] > INT32_MAX) continue;
            TcTerm atom = a->delta[pos];
            delta_begin(&x->delta_store);
            if (!delta_signal(x, atom) || !delta_enter(x, 0, 0, atom)) return false;
        }
    }
    return true;
}

static bool agenda_run(Explorer *x, TcOutcomes *o, RunVisits *visits, bool *finished) {
    RunAgenda a = {.order = CETTA_ORDER_EMPTY};
    x->scheduling = true;
    bool ok = retained_steps(x, o, &a, visits, finished);
    x->scheduling = false;
    free(a.order.nodes);
    free(a.proposal);
    free(a.delta);
    return ok;
}

static bool scheduled_run(Explorer *x, TcOutcomes *o, uint32_t q, RunVisits *visits,
                          bool *finished, bool *used, bool *gathered) {
    if (!schedule_program(x, q)) return true;
    if (!view_state(x, q)) return false;
    x->scheduling = true;
    x->next_len = 0;
    bool ok = collect_members(x);
    x->scheduling = false;
    if (!ok || x->solver.failed || x->terms->failed) return false;
    if (x->solver.incomplete) { *used = true; return true; }
    if (!x->members) { *used = true; *finished = true; return true; }
    *gathered = true;
    if (!isolated_heads(x) || x->members > x->view.size ||
        x->members > SIZE_MAX / (2 * sizeof(RunChange)) ||
        x->next_len > INT32_MAX - x->view.size) {
        *used = true;
        return agenda_run(x, o, visits, finished);
    }
    RunChange *steps = calloc(x->members, sizeof *steps);
    RunChange *tmp = calloc(x->members, sizeof *tmp);
    if (!steps || !tmp) { free(tmp); free(steps); return true; }
    bool prepared = wave_changes(x, steps) && wave_order(x, steps, tmp);
    free(tmp);
    if (prepared) {
        *used = true;
        /* One edit per coalesced pair. The choices partition the change
         * buffer and every emitted choice is visited exactly once. */
        size_t done = 0;
        while (done < x->members && spend(x)) {
            if (!done && x->members > 1) wave_edit_room(&o->edit, x->changes / 2);
            if (!wave_publish(x, o, steps[done])) { ok = false; break; }
            ++done;
        }
        *finished = ok && done == x->members;
    }
    free(steps);
    if (!prepared) {
        *used = true;
        return agenda_run(x, o, visits, finished);
    }
    return ok;
}
