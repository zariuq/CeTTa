/* Refine a checked normalizing prefix into independent worker inputs.
 *
 * The components contain whole mutable carriers. A read or a store test
 * of such a carrier joins its writer's component. Every other read sees
 * a fixed part of the input. Within a component, preserved columns allow
 * a finer decomposition. For a multiset there is one further case:
 * unary rules with immutable reads extend additively from one occurrence
 * to a bag. That argument would fail for a set or for a join. */

#include "../mam/cetta_mam_postings.h"

typedef enum { WHOLE_COMPONENT, PRESERVED_KEY, SINGLE_OCCURRENCE } Division;
typedef struct { Key shape; size_t component; } MutableCarrier;
typedef struct { size_t component; TcTerm key; bool possible; } Unit;
typedef struct {
    size_t *component;        /* one per rule, SIZE_MAX in residual search */
    Division *division;
    MutableCarrier *carriers;
    size_t ncarriers;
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
    free(d->carriers);
    free(d->units);
    free(d->owner);
    free(d->shared);
    cetta_mam_postings_free(&d->postings);
    tc_spelling_close(&d->names);
}

static Key shape_of(const TcTerms *terms, TcTerm atom) {
    uint32_t width = tc_length(terms, atom);
    return (Key){width ? tc_item(terms, atom, 0) : atom, width, 0};
}

static size_t carrier_of(const MutableCarrier *carriers, size_t count, Key shape) {
    for (size_t i = 0; i < count; ++i)
        if (carriers[i].shape.head == shape.head && carriers[i].shape.width == shape.width) return i;
    return SIZE_MAX;
}

static size_t root_component(size_t *parents, size_t i) {
    while (parents[i] != i) {
        parents[i] = parents[parents[i]];
        i = parents[i];
    }
    return i;
}

static void connect(size_t *parents, size_t i, size_t j) {
    i = root_component(parents, i);
    j = root_component(parents, j);
    if (i < j) parents[j] = i;
    else parents[i] = j;
}

static bool components(const System *s, const Schedule *plan, Domains *d) {
    const TcTerms *t = s->terms;
    size_t count = s->view.rules;
    d->component = calloc(count, sizeof(*d->component));
    d->division = calloc(count, sizeof(*d->division));
    d->carriers = calloc(s->view.terms, sizeof(*d->carriers));
    if (!d->component || !d->division || !d->carriers) return false;
    for (size_t i = 0; i < count; ++i) {
        d->component[i] = plan->prefix[i] ? i : SIZE_MAX;
        if (!plan->prefix[i]) continue;
        const TcStoredRule *r = s->view.rule + i;
        for (size_t j = 0; j < (size_t)r->takes + r->makes; ++j) {
            TcTerm atom = j < r->takes ? takes(s, r)[j] : makes(s, r)[j-r->takes];
            Key shape = shape_of(t, atom);
            size_t k = carrier_of(d->carriers, d->ncarriers, shape);
            if (k == SIZE_MAX) d->carriers[d->ncarriers++] = (MutableCarrier){shape, i};
            else connect(d->component, i, d->carriers[k].component);
        }
    }
    for (size_t i = 0; i < count; ++i) if (plan->prefix[i]) {
        const TcStoredRule *r = s->view.rule + i;
        if (plan->initial) connect(d->component, 0, i); /* use the certified keys in full */
        for (size_t j = 0; j < (size_t)r->reads + r->check_count; ++j) {
            TcTerm p;
            if (j < r->reads) p = reads(s, r)[j];
            else {
                TcCheck c = check_at(s, r, j-r->reads);
                if (!store_test(c)) continue;
                p = c.left;
            }
            if (!rigid_atom(t, p)) return false;
            size_t k = carrier_of(d->carriers, d->ncarriers, shape_of(t, p));
            if (k != SIZE_MAX) connect(d->component, i, d->carriers[k].component);
        }
    }
    for (size_t i = 0; i < count; ++i)
        if (plan->prefix[i]) d->component[i] = root_component(d->component, i);
    for (size_t k = 0; k < d->ncarriers; ++k)
        d->carriers[k].component = d->component[d->carriers[k].component];
    return true;
}

static bool install_columns(Domains *d, size_t root, const Key *columns, size_t width) {
    for (size_t i = 0; i < d->ncarriers; ++i) if (d->carriers[i].component == root) {
        Key *shape = &d->carriers[i].shape;
        size_t k = 0;
        while (k < width && (shape->head != columns[k].head || shape->width != columns[k].width)) ++k;
        if (k == width || !columns[k].field || columns[k].field >= shape->width) return false;
        shape->field = columns[k].field;
    }
    d->division[root] = PRESERVED_KEY;
    return true;
}

static bool additive(const System *s, const Domains *d) {
    if (s->how->store != TC_STORE_MULTISET) return false;
    for (size_t i = 0; i < s->view.rules; ++i) {
        const TcStoredRule *r = s->view.rule + i;
        if (r->takes != 1) return false;
        for (size_t j = 0; j < r->reads; ++j)
            if (carrier_of(d->carriers, d->ncarriers, shape_of(s->terms, reads(s,r)[j])) != SIZE_MAX)
                return false;
        for (size_t j = 0; j < r->check_count; ++j) {
            TcCheck c = check_at(s, r, j);
            if (store_test(c) && carrier_of(d->carriers, d->ncarriers, shape_of(s->terms, c.left)) != SIZE_MAX)
                return false;
        }
    }
    return true;
}

static bool divisions(const System *s, const Schedule *plan, Domains *d) {
    if (plan->initial)
        return plan->selected == s->view.rules && install_columns(d, 0, plan->columns, plan->width);
    TcStoredRule *rows = calloc(plan->selected, sizeof(*rows));
    if (!rows) return false;
    bool ok = true;
    for (size_t i = 0; ok && i < s->view.rules; ++i) if (d->component[i] == i) {
        System part = *s;
        part.view.rule = rows;
        part.view.rules = 0;
        for (size_t j = 0; j < s->view.rules; ++j)
            if (d->component[j] == i) rows[part.view.rules++] = s->view.rule[j];
        Partition p = {0};
        if (operands(&part, &p) && discover_columns(&part, &p) && group_seed(&part, &p))
            ok = install_columns(d, i, p.columns, p.width);
        else if (p.allocation_failed) ok = false;
        else if (additive(&part, d)) d->division[i] = SINGLE_OCCURRENCE;
        partition_free(&p);
    }
    free(rows);
    return ok;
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
        d->owner[i] = SIZE_MAX;
        if (plan->initial && !plan->initial[i]) continue;
        TcTerm value = s->seed[i];
        size_t k = carrier_of(d->carriers, d->ncarriers, shape_of(s->terms, value));
        if (k == SIZE_MAX) {
            d->shared[i] = true;
            continue;
        }
        MutableCarrier c = d->carriers[k];
        Division mode = d->division[c.component];
        TcTerm key = mode == PRESERVED_KEY ? tc_item(s->terms, value, c.shape.field) : 0;
        if (key && tc_has_binding(s->terms, key)) return false;
        Unit unit = {c.component, key, false};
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
        for (size_t r = 0; !d->units[j].possible && r < s->view.rules; ++r)
            if (d->component[r] == c.component && overlaps(s->terms, &value, 1,
                takes(s, s->view.rule+r), s->view.rule[r].takes)) d->units[j].possible = true;
    }
    return true;
}

/* Index occurrences in source order. Immutable rows are visible to
 * workers but enter the recombined state only from the original seed. */
static bool domains(const System *s, const Schedule *plan, Domains *d) {
    if (s->count < 2 || s->count > UINT32_MAX || (plan->initial && plan->selected != s->view.rules) ||
        !components(s, plan, d) || !divisions(s, plan, d)) return false;
    d->owner = calloc(s->count, sizeof(*d->owner));
    d->shared = calloc(s->count, sizeof(*d->shared));
    d->units = calloc(s->count, sizeof(*d->units));
    if (!d->owner || !d->shared || !d->units) return false;
    CettaMamRowIndex groups = {0};
    bool ok = assign_units(s, plan, d, &groups);
    cetta_mam_row_release(&groups);
    if (!ok) return false;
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
    if (used < 2 || !cetta_mam_postings_build(&d->postings, used, d->owner, d->shared, s->count))
        return false;
    d->names = tc_spelling_view(s->terms, tc_program_spellings(s->program), s->seed, s->count, TC_SPELL_SOURCE);
    return true;
}
