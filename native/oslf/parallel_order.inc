/* Each independent group owns a program, a native term table and its
 * selected run. The coordinator moves ownership to workers at wave
 * start and takes it back at the barrier. No worker sees the source or
 * the accumulating result. A failed wave publishes nothing. */

typedef struct {
    TcTerms *terms;
    TcProgram *program;
    TcInterpretation policy;
    TcOutcomes *path;
    TcTermMemo reads;
    size_t unit;
    uint64_t work, states;
    Key *slots;
    uint32_t nslots;
    TcalcWork charges;
    uint64_t *activation;
    bool complete;
} LocalRun;

typedef struct {
    TcTerms *terms;
    TcProgram *program;
    TcTransfer *source;
    Planning *planning;
    Key *carriers;
    CettaMamRowIndex shapes;
    TcTermMemo labels;
    uint64_t steps;
    bool flow;
} Assembly;

static void local_release(LocalRun *job) {
    tc_outcomes_free(job->path);
    tc_program_free(job->program);
    tc_terms_free(job->terms);
    free(job->reads.slots);
    free(job->slots);
    free(job->activation);
    *job = (LocalRun){0};
}

static void assembly_release(Assembly *a) {
    tc_transfer_close(a->source);
    tc_program_free(a->program);
    tc_terms_free(a->terms);
    cetta_mam_row_release(&a->shapes);
    free(a->carriers);
    free(a->labels.slots);
}

static bool transfer_occurrence(TcTransfer *copy, const TcSpellingView *names, size_t i,
                                TcTerm *out, TcSpelling *spelling) {
    TcSpelling original = tc_spelling_at(names, i);
    *out = tc_transfer_term(copy, names->atoms[i]);
    *spelling = tc_transfer_spelling(copy, original);
    return *out && (!original || *spelling);
}

static bool read_in_component(const System *s, const Domains *d, size_t component, TcTerm atom) {
    CettaMamPostingCursor rules = cetta_mam_postings_open(&d->rules, component);
    size_t i;
    while ((i = cetta_mam_postings_next(&rules)) != SIZE_MAX) {
        if (!inspection(s)) return false;
        const TcStoredRule *r = s->view.rule + i;
        if (overlaps(s, &atom, 1, reads(s,r), r->reads)) return true;
        if (!inspections(s, r->check_count)) return false;
        for (size_t j = 0; j < r->check_count; ++j) {
            TcCheck c = check_at(s, r, j);
            if (store_test(c) && may_meet(s, atom, tested_port(s->terms, c))) return true;
        }
    }
    return false;
}

static bool prepare_local(const System *s, const Schedule *plan, const Domains *d, size_t index, LocalRun *job) {
    if (!inspection(s) || !inspections(s, plan->nslots)) return false;
    job->unit = index;
    job->policy = *s->how;
    job->policy.observe = TC_OBSERVE_RUN;
    job->policy.schedule = RUN_SCHEDULE_CANONICAL;
    job->policy.region = NULL;
    /* Reserve at least one unit for recombination. Work is divided by
     * source group, independently of how many workers take the jobs. */
    uint64_t available = s->how->budget - 1;
    job->policy.budget = available / d->count + (index < available % d->count);
    job->terms = tc_terms_new();
    if (!job->terms || !(job->program = tc_program_new(job->terms))) return false;
    TcTransfer *copy = planned_transfer(s->planning, s->terms, job->terms);
    if (!copy) return false;
    size_t component = d->units[index].component;
    bool ok = true;
    CettaMamPostingCursor rules = cetta_mam_postings_open(&d->rules, component);
    size_t row;
    while (ok && (row = cetta_mam_postings_next(&rules)) != SIZE_MAX)
        ok = add_rule(s, row, job->program, copy);
    if (ok && plan->nslots) {
        job->nslots = plan->nslots;
        job->slots = calloc(job->nslots, sizeof(*job->slots));
        ok = job->slots && transfer_slots(copy, plan, job->slots);
    }
    CettaMamPostingCursor cursor = cetta_mam_postings_open(&d->postings, index);
    size_t i;
    while (ok && (i = cetta_mam_postings_next(&cursor)) != SIZE_MAX) {
        if (!inspection(s)) { ok = false; break; }
        if (d->shared[i] && !read_in_component(s, d, component, s->seed[i])) continue;
        TcTerm value;
        TcSpelling spelling;
        ok = transfer_occurrence(copy, &d->names, i, &value, &spelling) &&
             tc_add_occurrence(job->program, value, spelling);
        if (ok && d->shared[i]) {
            uint32_t previous = tc_memo_get(&job->reads, value);
            uint32_t copies = s->how->store == TC_STORE_SET ? 1 : previous + 1;
            ok = copies && tc_memo_put(&job->reads, value, copies);
        }
    }
    tc_transfer_close(copy);
    if (!ok || stopped(s)) return false;
    System local = inspect(job->program, job->terms, &job->policy, false, false);
    local.planning = s->planning;
    job->activation = wake_after(&local);
    return !stopped(s);
}

static bool run_local(void *worker, void *jobs, size_t index) {
    (void)worker;
    LocalRun *local = (LocalRun *)jobs + index;
    TcOutcomes *r = local->path = execute_prefix(local->program, &local->policy, NULL,
                                                &local->work, &local->states, local->slots,
                                                local->nslots, &local->charges, local->activation);
    local->complete = finished(r) && tc_outcomes_count(r) && !tc_outcomes_cyclic(r) &&
                      local->work <= local->policy.budget;
    /* Finish the submitted wave so a rejected job cannot make the cost
     * depend on which worker won the race to report a failure. */
    return true;
}

static bool assembly_add(Assembly *a, TcTerm value, TcSpelling spelling, bool visible) {
    if (visible && tc_has_binding(a->terms, value) &&
        (!consistent_spelling(a->terms, &a->labels, value, spelling) ||
         (a->flow && !opaque_labels(a->planning, a->terms, &a->labels, value, spelling, 0)))) return false;
    return tc_add_occurrence(a->program, value, spelling);
}

/* Retain original reads exactly once. An unselected key returns unchanged,
 * together with all of its alternatives in the residual program. */
static bool assembly_begin(const System *s, const Schedule *plan, const Domains *d, Assembly *a) {
    a->planning = s->planning;
    if (!inspections(s, d->ncarriers) || !inspections(s, s->view.rules) ||
        !inspections(s, s->count)) return false;
    a->flow = tc_program_has_binding(s->program) && visible_feed(s, plan);
    if (a->flow && !opaque_consumers(s, plan)) return false;
    a->terms = tc_terms_new();
    if (!a->terms || !(a->program = tc_program_new(a->terms)) ||
        !(a->source = planned_transfer(s->planning, s->terms, a->terms))) return false;
    a->carriers = calloc(d->ncarriers, sizeof(*a->carriers));
    if (!a->carriers) return false;
    for (size_t k = 0; k < d->ncarriers; ++k) {
        a->carriers[k] = d->carriers[k];
        if (!(a->carriers[k].head = tc_transfer_term(a->source, d->carriers[k].head)) ||
            !shape_insert(&a->shapes, a->carriers, k))
            return false;
    }
    for (size_t i = 0; i < s->view.rules; ++i)
        if ((plan->initial || !plan->prefix[i]) && !add_rule(s, i, a->program, a->source))
            return false;
    for (size_t i = 0; i < s->count; ++i) if (d->owner[i] == SIZE_MAX) {
        TcTerm value;
        TcSpelling spelling;
        if (!transfer_occurrence(a->source, &d->names, i, &value, &spelling) ||
            !assembly_add(a, value, spelling, !plan->initial || plan->initial[i])) return false;
    }
    return true;
}

/* Unary multiset inputs can produce the same intermediate atom. Preserve
 * the serial display criterion across their paths as well as within each
 * one. A component or keyed projection already has disjoint mutable atoms. */
static bool cross_spelling(Assembly *a, LocalRun *job, TcTransfer *copy) {
    if (!tc_program_has_binding(job->program)) return true;
    for (size_t i = 0; i+1 < tc_outcomes_count(job->path); ++i) {
        size_t count;
        const TcTerm *atoms = tc_outcome_atoms(job->path, i, &count);
        if (!charge_planning(a->planning, 1) || !charge_planning(a->planning, count)) return false;
        TcSpelling names = tc_listed_spellings(job->terms, job->path, i, false);
        TcSpellingView view = tc_spelling_view(job->terms, names, atoms, count, TC_SPELL_SOURCE);
        bool ok = true;
        for (size_t k = 0; ok && k < count; ++k) if (tc_has_binding(job->terms, atoms[k])) {
            TcTerm value;
            TcSpelling spelling;
            ok = transfer_occurrence(copy, &view, k, &value, &spelling) &&
                 consistent_spelling(a->terms, &a->labels, value, spelling);
        }
        tc_spelling_close(&view);
        if (!ok) return false;
    }
    return true;
}

static bool assembly_include(Assembly *a, const Domains *d, LocalRun *job) {
    Unit unit = d->units[job->unit];
    TcTerm key = unit.key ? tc_transfer_term(a->source, unit.key) : 0;
    if (unit.key && !key) return false;
    size_t last = tc_outcomes_count(job->path) - 1, count;
    const TcTerm *atoms = tc_outcome_atoms(job->path, last, &count);
    if (!charge_planning(a->planning, count)) return false;
    TcTransfer *copy = planned_transfer(a->planning, job->terms, a->terms);
    if (!copy) return false;
    TcSpelling names = tc_listed_spellings(job->terms, job->path, last, false);
    TcSpellingView view = tc_spelling_view(job->terms, names, atoms, count, TC_SPELL_SOURCE);
    bool ok = d->division[unit.component] != SINGLE_OCCURRENCE || cross_spelling(a, job, copy);
    for (size_t i = 0; ok && i < count; ++i) {
        uint32_t shared = tc_memo_get(&job->reads, atoms[i]);
        if (shared) {
            tc_memo_replace(&job->reads, atoms[i], shared-1);
            continue;
        }
        TcTerm value;
        TcSpelling spelling;
        ok = transfer_occurrence(copy, &view, i, &value, &spelling);
        if (!ok) break;
        size_t k = shape_find(a->planning, &a->shapes, a->carriers, carrier_key(a->terms, value));
        if (k == SIZE_MAX || d->roots[k] != unit.component ||
            (key && tc_item(a->terms, value, a->carriers[k].field) != key)) {
            ok = false;
            break;
        }
        ok = assembly_add(a, value, spelling, true);
    }
    tc_spelling_close(&view);
    tc_transfer_close(copy);
    if (!ok || job->reads.used || last > UINT64_MAX - a->steps)
        return false;
    a->steps += last;
    return true;
}

/* Launch only after proof and separation checks. The pool joins the entire
 * wave before the coordinator imports any output. Earlier successful waves
 * remain private until the residual exploration is complete. */
static bool parallel_order(Client *c, TcProgram *program, const TcInterpretation *how, TcalcReport *report) {
    System s = inspect(program, tc_program_terms(program), how, false, false);
    s.planning = &c->planning;
    Domains d = {0};
    Assembly a = {0};
    LocalRun *jobs = NULL;
    TcOutcomes *result = NULL;
    CettaMamParallelPool *team = NULL;
    long cpus = sysconf(_SC_NPROCESSORS_ONLN);
    uint32_t workers = c->workers;
    bool ok = false;
    /* A local action followed by a stop costs at least two visits. On
     * tight bounds prefer the serial path, which shares the stop visit. */
    if (cpus < 2 || how->budget <= 4 || how->budget-2 < s.count ||
        !domains(&s, &c->plan, &d) || how->budget <= d.count ||
        how->budget - d.count <= d.count || how->budget - d.count < s.count) goto done;
    if ((unsigned long)cpus < workers) workers = (uint32_t)cpus;
    if (d.count < workers) workers = (uint32_t)d.count;
    if (workers < 2 || !inspections(&s, workers) || !(jobs = calloc(workers, sizeof(*jobs))) ||
        !assembly_begin(&s, &c->plan, &d, &a)) goto done;
    team = cetta_mam_parallel_pool_create(workers, cetta_deep_call_stack(), NULL, NULL, NULL);
    if (!team) goto done;
    for (size_t first = 0; first < d.count;) {
        size_t wave = d.count - first < workers ? d.count - first : workers;
        for (size_t i = 0; i < wave; ++i)
            if (!prepare_local(&s, &c->plan, &d, first+i, jobs+i)) goto done;
        bool complete = cetta_mam_parallel_wave_run(team, wave, jobs, run_local) == SIZE_MAX;
        /* Debit every launched exploration, including those after the
         * first failed job and before a failed spelling check or import. */
        for (size_t i = 0; i < wave; ++i) {
            c->charges.parallel = tcalc_work_add(c->charges.parallel, jobs[i].work);
            c->charges.indexed = tcalc_work_add(c->charges.indexed, jobs[i].charges.indexed);
            c->charges.skipped = tcalc_work_add(c->charges.skipped, jobs[i].charges.skipped);
            c->attempted_states = tcalc_work_add(c->attempted_states, jobs[i].states);
            if (!jobs[i].complete) complete = false;
        }
        if (!complete) goto done;
        for (size_t i = 0; i < wave; ++i) {
            if (!preserves_spelling(jobs[i].program, &jobs[i].policy, NULL,
                                    jobs[i].path, &c->planning) ||
                !assembly_include(&a, &d, jobs+i)) goto done;
            local_release(jobs+i);
        }
        first += wave;
    }
    cetta_mam_parallel_pool_destroy(team);
    team = NULL;
    if (stopped(&s) || c->charges.parallel >= how->budget) goto done;
    TcInterpretation residual = *how;
    residual.budget -= c->charges.parallel;
    result = checked_path(a.program, &residual, NULL, &c->charges.residual, &c->attempted_states);
    if (!finished(result) || !tc_outcomes_states(result) ||
        tc_outcomes_states(result) > UINT64_MAX - a.steps ||
        tc_outcomes_work(result) > residual.budget) goto done;
    ok = report_ready(c, report, a.terms, result, 0, tc_outcomes_count(result),
                      a.steps + tc_outcomes_states(result));
    if (ok) {
        c->run = result;
        result = NULL;
        c->result_terms = a.terms;
        a.terms = NULL;
        if (c->err) fprintf(c->err, "oslf: checked terminating prefix for final outcomes "
                            "(%zu independent groups, team %u)\n", d.count, workers);
    }
done:
    cetta_mam_parallel_pool_destroy(team);
    if (jobs) for (uint32_t i = 0; i < workers; ++i) local_release(jobs+i);
    free(jobs);
    tc_outcomes_free(result);
    assembly_release(&a);
    domains_free(&d);
    return ok;
}
