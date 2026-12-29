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
} LocalRun;

typedef struct {
    TcTerms *terms;
    TcProgram *program;
    TcTransfer *source;
    MutableCarrier *carriers;
    TcTermMemo labels;
    uint64_t steps, work;
    bool flow;
} Assembly;

static void local_release(LocalRun *job) {
    tc_outcomes_free(job->path);
    tc_program_free(job->program);
    tc_terms_free(job->terms);
    free(job->reads.slots);
    *job = (LocalRun){0};
}

static void assembly_release(Assembly *a) {
    tc_transfer_close(a->source);
    tc_program_free(a->program);
    tc_terms_free(a->terms);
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
    for (size_t i = 0; i < s->view.rules; ++i) if (d->component[i] == component) {
        const TcStoredRule *r = s->view.rule + i;
        if (overlaps(s->terms, &atom, 1, reads(s,r), r->reads)) return true;
        for (size_t j = 0; j < r->check_count; ++j) {
            TcCheck c = check_at(s, r, j);
            if (store_test(c) && may_meet(s->terms, atom, c.left)) return true;
        }
    }
    return false;
}

static bool prepare_local(const System *s, const Domains *d, size_t index, LocalRun *job) {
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
    TcTransfer *copy = tc_transfer_open(s->terms, job->terms);
    if (!copy) return false;
    size_t component = d->units[index].component;
    bool ok = true;
    for (size_t i = 0; ok && i < s->view.rules; ++i)
        if (d->component[i] == component) ok = add_rule(s, i, job->program, copy);
    CettaMamPostingCursor cursor = cetta_mam_postings_open(&d->postings, index);
    size_t i;
    while (ok && (i = cetta_mam_postings_next(&cursor)) != SIZE_MAX) {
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
    return ok;
}

static bool run_local(void *worker, void *jobs, size_t index) {
    (void)worker;
    LocalRun *local = (LocalRun *)jobs + index;
    TcOutcomes *r = local->path = checked_path(local->program, &local->policy, NULL);
    return finished(r) && tc_outcomes_count(r) && !tc_outcomes_cyclic(r) &&
           tc_outcomes_work(r) <= local->policy.budget &&
           preserves_spelling(local->program, &local->policy, NULL, r);
}

static bool assembly_add(Assembly *a, TcTerm value, TcSpelling spelling, bool visible) {
    if (visible && tc_has_binding(a->terms, value) &&
        (!consistent_spelling(a->terms, &a->labels, value, spelling) ||
         (a->flow && !opaque_labels(a->terms, &a->labels, value, spelling, 0)))) return false;
    return tc_add_occurrence(a->program, value, spelling);
}

/* Retain original reads exactly once. An unselected key returns unchanged,
 * together with all of its alternatives in the residual program. */
static bool assembly_begin(const System *s, const Schedule *plan, const Domains *d, Assembly *a) {
    a->flow = tc_program_has_binding(s->program) && visible_feed(s, plan);
    if (a->flow && !opaque_consumers(s, plan)) return false;
    a->terms = tc_terms_new();
    if (!a->terms || !(a->program = tc_program_new(a->terms)) ||
        !(a->source = tc_transfer_open(s->terms, a->terms))) return false;
    a->carriers = calloc(d->ncarriers, sizeof(*a->carriers));
    if (!a->carriers) return false;
    for (size_t k = 0; k < d->ncarriers; ++k) {
        a->carriers[k] = d->carriers[k];
        if (!(a->carriers[k].shape.head = tc_transfer_term(a->source, d->carriers[k].shape.head)))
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
    TcTransfer *copy = tc_transfer_open(job->terms, a->terms);
    if (!copy) return false;
    size_t last = tc_outcomes_count(job->path) - 1, count;
    const TcTerm *atoms = tc_outcome_atoms(job->path, last, &count);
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
        size_t k = carrier_of(a->carriers, d->ncarriers, shape_of(a->terms, value));
        if (k == SIZE_MAX || a->carriers[k].component != unit.component ||
            (key && tc_item(a->terms, value, a->carriers[k].shape.field) != key)) {
            ok = false;
            break;
        }
        ok = assembly_add(a, value, spelling, true);
    }
    tc_spelling_close(&view);
    tc_transfer_close(copy);
    uint64_t spent = tc_outcomes_work(job->path);
    if (!ok || job->reads.used || last > UINT64_MAX - a->steps || spent > UINT64_MAX - a->work)
        return false;
    a->steps += last;
    a->work += spent;
    return true;
}

/* Launch only after proof and separation checks. The pool joins the entire
 * wave before the coordinator imports any output. Earlier successful waves
 * remain private until the residual exploration is complete. */
static bool parallel_order(Client *c, TcProgram *program, const TcInterpretation *how, TcalcReport *report) {
    System s = inspect(program, tc_program_terms(program), how, false, false);
    Domains d = {0};
    Assembly a = {0};
    LocalRun *jobs = NULL;
    TcOutcomes *result = NULL;
    CettaMamParallelPool *team = NULL;
    long cpus = sysconf(_SC_NPROCESSORS_ONLN);
    uint32_t workers = c->workers;
    bool ok = false;
    if (cpus < 2 || !domains(&s, &c->plan, &d) || how->budget <= d.count) goto done;
    if ((unsigned long)cpus < workers) workers = (uint32_t)cpus;
    if (d.count < workers) workers = (uint32_t)d.count;
    if (workers < 2 || !(jobs = calloc(workers, sizeof(*jobs))) ||
        !assembly_begin(&s, &c->plan, &d, &a)) goto done;
    team = cetta_mam_parallel_pool_create(workers, cetta_deep_call_stack(), NULL, NULL, NULL);
    if (!team) goto done;
    for (size_t first = 0; first < d.count;) {
        size_t wave = d.count - first < workers ? d.count - first : workers;
        for (size_t i = 0; i < wave; ++i)
            if (!prepare_local(&s, &d, first+i, jobs+i)) goto done;
        if (cetta_mam_parallel_wave_run(team, wave, jobs, run_local) != SIZE_MAX) goto done;
        for (size_t i = 0; i < wave; ++i) {
            if (!assembly_include(&a, &d, jobs+i)) goto done;
            local_release(jobs+i);
        }
        first += wave;
    }
    cetta_mam_parallel_pool_destroy(team);
    team = NULL;
    if (a.work >= how->budget) goto done;
    TcInterpretation residual = *how;
    residual.budget -= a.work;
    result = checked_path(a.program, &residual, NULL);
    if (!finished(result) || !tc_outcomes_states(result) ||
        tc_outcomes_states(result) > UINT64_MAX - a.steps ||
        tc_outcomes_work(result) > residual.budget) goto done;
    ok = report_ready(c, report, a.terms, result, 0, tc_outcomes_count(result),
                      a.steps + tc_outcomes_states(result), a.work + tc_outcomes_work(result));
    if (ok) {
        c->run = result;
        result = NULL;
        c->result_terms = a.terms;
        a.terms = NULL;
        fprintf(c->err, "oslf: checked terminating prefix for final outcomes "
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
