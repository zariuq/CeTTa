/* Refine a checked normalizing prefix into independent worker inputs.
 *
 * The components contain whole mutable carriers. A read or a store test
 * of such a carrier joins its writer's component. Every other read sees
 * a fixed part of the input. Within a component, preserved columns allow
 * a finer decomposition. For a multiset there is one further case:
 * unary rules with immutable reads extend additively from one occurrence
 * to a bag. That argument would fail for a set or for a join. */

typedef enum { WHOLE_COMPONENT, PRESERVED_KEY, SINGLE_OCCURRENCE } Division;
typedef struct { size_t component; TcTerm key; bool possible; } Unit;
typedef struct {
    size_t *component;        /* one per rule, SIZE_MAX in residual search */
    Division *division;
    Key *carriers;
    CettaMamRowIndex shapes;
    size_t *roots, ncarriers;
    CettaMamPostings rules;
    Unit *units;
    size_t count;
    size_t *owner;            /* initial occurrence -> unit or SIZE_MAX */
    bool *shared;             /* read-only occurrences copied into jobs */
    CettaMamPostings postings;
    TcSpellingView names;
} Domains;

static void domains_free(Domains *d) {
    free(d->component);
    free(d->division);
    cetta_mam_row_release(&d->shapes);
    cetta_mam_postings_free(&d->rules);
    free(d->carriers);
    free(d->roots);
    free(d->units);
    free(d->owner);
    free(d->shared);
    cetta_mam_postings_free(&d->postings);
    tc_spelling_close(&d->names);
}

static size_t carrier_of(const System *s, const Domains *d, TcTerm atom) {
    return shape_find(s->planning, &d->shapes, d->carriers, carrier_key(s->terms, atom));
}

static size_t root_component(const System *s, size_t *parents, size_t i) {
    while (parents[i] != i) {
        if (!inspection(s)) return SIZE_MAX;
        parents[i] = parents[parents[i]];
        i = parents[i];
    }
    return i;
}

static bool connect(const System *s, size_t *parents, size_t i, size_t j) {
    i = root_component(s, parents, i);
    j = root_component(s, parents, j);
    if (i == SIZE_MAX || j == SIZE_MAX) return false;
    if (i < j) parents[j] = i;
    else parents[i] = j;
    return true;
}

static bool components(const System *s, const Schedule *plan, Domains *d) {
    const TcTerms *t = s->terms;
    size_t count = s->view.rules;
    if (!inspections(s, count) || !inspections(s, s->view.terms) || !inspections(s, s->view.checks))
        return false;
    d->component = calloc(count, sizeof(*d->component));
    d->division = calloc(count, sizeof(*d->division));
    d->carriers = calloc(s->view.terms, sizeof(*d->carriers));
    d->roots = calloc(s->view.terms, sizeof(*d->roots));
    if (!d->component || !d->division || !d->carriers || !d->roots) return false;
    for (size_t i = 0; i < count; ++i) {
        d->component[i] = plan->prefix[i] ? i : SIZE_MAX;
        if (!plan->prefix[i]) continue;
        const TcStoredRule *r = s->view.rule + i;
        for (size_t j = 0; j < (size_t)r->takes + r->makes; ++j) {
            TcTerm atom = j < r->takes ? takes(s, r)[j] : makes(s, r)[j-r->takes];
            size_t k = carrier_of(s, d, atom);
            if (stopped(s)) return false;
            if (k == SIZE_MAX) {
                CettaMamRowKey shape = carrier_key(t, atom);
                k = d->ncarriers++;
                d->carriers[k] = (Key){shape.first, shape.second, 0};
                d->roots[k] = i;
                if (!shape_insert(&d->shapes, d->carriers, k)) return false;
            } else if (!connect(s, d->component, i, d->roots[k])) return false;
        }
    }
    for (size_t i = 0; i < count; ++i) if (plan->prefix[i]) {
        const TcStoredRule *r = s->view.rule + i;
        if (plan->initial && !connect(s, d->component, 0, i)) return false; /* one certified key family */
        for (size_t j = 0; j < (size_t)r->reads + r->check_count; ++j) {
            TcTerm p;
            if (j < r->reads) p = reads(s, r)[j];
            else {
                TcCheck c = check_at(s, r, j-r->reads);
                if (!store_test(c)) continue;
                p = tested_port(t, c);
            }
            if (!rigid_atom(t, p)) return false;
            size_t k = carrier_of(s, d, p);
            if (stopped(s) || (k != SIZE_MAX && !connect(s, d->component, i, d->roots[k])))
                return false;
        }
    }
    for (size_t i = 0; i < count; ++i)
        if (plan->prefix[i] && (d->component[i] = root_component(s, d->component, i)) == SIZE_MAX)
            return false;
    for (size_t k = 0; k < d->ncarriers; ++k)
        d->roots[k] = d->component[d->roots[k]];
    return inspections(s, count) &&
        cetta_mam_postings_build(&d->rules, count, d->component, NULL, count);
}

static bool install_columns(const System *s, Domains *d, size_t root, const Key *columns, size_t width) {
    if (width > UINT32_MAX) return false;
    for (size_t k = 0; k < width; ++k) {
        size_t i = shape_find(s->planning, &d->shapes, d->carriers, shape_at(columns, (uint32_t)k + 1));
        if (i == SIZE_MAX || d->roots[i] != root || d->carriers[i].field ||
            !columns[k].field || columns[k].field >= columns[k].width) return false;
        d->carriers[i].field = columns[k].field;
    }
    d->division[root] = PRESERVED_KEY;
    return true;
}

static bool additive(const System *s, const Domains *d) {
    if (s->how->store != TC_STORE_MULTISET || !inspections(s, s->view.rules)) return false;
    for (size_t i = 0; i < s->view.rules; ++i) {
        const TcStoredRule *r = s->view.rule + i;
        if (r->takes != 1 || !inspections(s, (uint64_t)r->reads + r->check_count)) return false;
        for (size_t j = 0; !stopped(s) && j < r->reads; ++j)
            if (carrier_of(s, d, reads(s,r)[j]) != SIZE_MAX)
                return false;
        for (size_t j = 0; !stopped(s) && j < r->check_count; ++j) {
            TcCheck c = check_at(s, r, j);
            if (store_test(c) && carrier_of(s, d, tested_port(s->terms, c)) != SIZE_MAX)
                return false;
        }
    }
    return true;
}

static bool divisions(const System *s, const Schedule *plan, Domains *d) {
    if (plan->initial)
        return plan->selected == s->view.rules && install_columns(s, d, 0, plan->columns, plan->width);
    if (!inspections(s, s->view.rules) || !inspections(s, s->count)) return false;
    /* Only the mutable seed atoms of this component can supply its
     * keys. Index once, then stream their occurrences in source order. */
    TcStoredRule *rows = calloc(plan->selected, sizeof(*rows));
    TcTerm *seed = calloc(s->count, sizeof(*seed));
    size_t *owner = calloc(s->count, sizeof(*owner));
    CettaMamPostings atoms = {0};
    bool ok = rows && seed && owner;
    for (size_t i = 0; ok && i < s->count; ++i) {
        size_t k = carrier_of(s, d, s->seed[i]);
        owner[i] = k == SIZE_MAX ? SIZE_MAX : d->roots[k];
        ok = !stopped(s);
    }
    ok = ok && cetta_mam_postings_build(&atoms, s->view.rules, owner, NULL, s->count);
    free(owner);
    for (size_t i = 0; ok && i < s->view.rules; ++i) if (d->component[i] == i) {
        System part = *s;
        part.view.rule = rows;
        part.view.rules = 0;
        CettaMamPostingCursor rules = cetta_mam_postings_open(&d->rules, i);
        size_t j;
        while ((j = cetta_mam_postings_next(&rules)) != SIZE_MAX)
            rows[part.view.rules++] = s->view.rule[j];
        part.seed = seed;
        part.count = 0;
        CettaMamPostingCursor members = cetta_mam_postings_open(&atoms, i);
        while ((j = cetta_mam_postings_next(&members)) != SIZE_MAX)
            seed[part.count++] = s->seed[j];
        Partition p = {0};
        if (operands(&part, &p) && discover_columns(&part, &p) && group_seed(&part, &p))
            ok = install_columns(s, d, i, p.columns, p.width);
        else if (stopped(s) || p.allocation_failed) ok = false;
        else if (additive(&part, d)) d->division[i] = SINGLE_OCCURRENCE;
        partition_free(&p);
    }
    cetta_mam_postings_free(&atoms);
    free(seed);
    free(rows);
    return ok && !stopped(s);
}

/* A preserved term is meaningful only in its own component. An
 * additive carrier gives a private job to each physical occurrence. */
static CettaMamRowKey unit_key(Unit unit) {
    return (CettaMamRowKey){(uint32_t)((uint64_t)unit.component >> 32),
                            (uint32_t)unit.component, unit.key};
}

static CettaMamRowKey unit_at(const void *store, uint32_t number) {
    return unit_key(((const Unit *)store)[number - 1]);
}

static bool assign_units(const System *s, const Schedule *plan, Domains *d, CettaMamRowIndex *groups) {
    CettaMamRowView view = {d->units, unit_at};
    for (size_t i = 0; i < s->count; ++i) {
        if (!inspection(s)) return false;
        d->owner[i] = SIZE_MAX;
        if (plan->initial && !plan->initial[i]) continue;
        TcTerm value = s->seed[i];
        size_t k = carrier_of(s, d, value);
        if (stopped(s)) return false;
        if (k == SIZE_MAX) {
            d->shared[i] = true;
            continue;
        }
        size_t component = d->roots[k];
        Division mode = d->division[component];
        TcTerm key = mode == PRESERVED_KEY ? tc_item(s->terms, value, d->carriers[k].field) : 0;
        if (key && tc_has_binding(s->terms, key)) return false;
        Unit unit = {component, key, false};
        CettaMamRowKey label = unit_key(unit);
        uint32_t number = mode == SINGLE_OCCURRENCE ? 0 : cetta_mam_row_get(groups, view, label);
        if (!number) {
            d->units[d->count++] = unit;
            number = (uint32_t)d->count;
            if (mode != SINGLE_OCCURRENCE &&
                !cetta_mam_row_insert(groups, view, label, number, NULL)) return false;
        }
        size_t j = number - 1u;
        d->owner[i] = j;
        CettaMamPostingCursor rules = cetta_mam_postings_open(&d->rules, component);
        size_t r;
        while (!d->units[j].possible && (r = cetta_mam_postings_next(&rules)) != SIZE_MAX) {
            if (!inspection(s)) return false;
            if (overlaps(s, &value, 1,
                takes(s, s->view.rule+r), s->view.rule[r].takes)) d->units[j].possible = true;
        }
    }
    return true;
}

/* Index occurrences in source order. Immutable rows are visible to
 * workers but enter the recombined state only from the original seed. */
static bool domains(const System *s, const Schedule *plan, Domains *d) {
    if (s->count < 2 || s->count > UINT32_MAX || (plan->initial && plan->selected != s->view.rules) ||
        !components(s, plan, d) || !divisions(s, plan, d)) return false;
    if (!inspections(s, d->ncarriers) || !inspections(s, s->count)) return false;
    for (size_t i = 0; i < d->ncarriers; ++i)
        if (d->division[d->roots[i]] == PRESERVED_KEY && !d->carriers[i].field) return false;
    d->owner = calloc(s->count, sizeof(*d->owner));
    d->shared = calloc(s->count, sizeof(*d->shared));
    d->units = calloc(s->count, sizeof(*d->units));
    if (!d->owner || !d->shared || !d->units) return false;
    CettaMamRowIndex groups = {0};
    bool ok = assign_units(s, plan, d, &groups);
    cetta_mam_row_release(&groups);
    if (!ok || !inspections(s, d->count) || !inspections(s, s->count)) return false;
    size_t *map = calloc(d->count ? d->count : 1, sizeof(*map));
    if (!map) return false;
    size_t used = 0;
    for (size_t i = 0; i < d->count; ++i) {
        map[i] = SIZE_MAX;
        if (d->units[i].possible) {
            map[i] = used;
            d->units[used++] = d->units[i];
        }
    }
    for (size_t i = 0; i < s->count; ++i)
        if (d->owner[i] != SIZE_MAX) d->owner[i] = map[d->owner[i]];
    d->count = used;
    free(map);
    if (used < 2 || !inspections(s, s->count) ||
        !cetta_mam_postings_build(&d->postings, used, d->owner, d->shared, s->count))
        return false;
    d->names = tc_spelling_view(s->terms, tc_program_spellings(s->program), s->seed, s->count, TC_SPELL_SOURCE);
    return true;
}
