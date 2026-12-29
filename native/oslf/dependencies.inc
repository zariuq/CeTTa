/* Candidate rules for one immutable, closed Transform presentation.
 *
 * A different rigid carrier or a different literal in the same column
 * proves non-overlap. Everything else still goes through the original
 * matcher. An unknown head visits every carrier, and a variable or a
 * scoped argument visits both the literal and the unrestricted lists.
 * No table entry certifies an actual match.
 *
 * The index owns only numbers local to this inspection. The rows are
 * ephemeral and never cross into the term table of a worker or another
 * revision. Failure to build it leaves the complete candidate list. */
#include "../mam/cetta_mam_row_index.h"
#include "../mam/cetta_mam_slot_order.h"

static bool rigid_atom(const TcTerms *terms, TcTerm atom) {
    if (dynamic(terms, atom)) return false;
    if (tc_kind(terms, atom) != TC_EXPRESSION) return true;
    if (!tc_length(terms, atom)) return false;
    TcKind head = tc_kind(terms, tc_item(terms, atom, 0));
    return head == TC_SYMBOL || head == TC_STRING;
}

static CettaMamRowKey carrier_key(const TcTerms *terms, TcTerm atom) {
    uint32_t width = tc_length(terms, atom);
    return (CettaMamRowKey){0, width ? tc_item(terms, atom, 0) : atom, width};
}

enum DepRole { DEP_TAKE, DEP_READ, DEP_TEST, DEP_MAKE, DEP_SEED, DEP_SAME, DEP_ROLES };
enum { DEP_CONSUMES = 1u << DEP_TAKE, DEP_READS = 1u << DEP_READ,
       DEP_TESTS = 1u << DEP_TEST, DEP_WRITES = 1u << DEP_MAKE };

typedef struct { TcTerm sample; uint32_t column; bool separated; } DepSplit;

typedef struct {
    CettaMamRowKey key;
    uint32_t first[DEP_ROLES];
    DepSplit split;
} DepCarrier;

typedef struct {
    CettaMamRowKey key;
    uint32_t first[DEP_ROLES];
} DepSlice;

typedef struct {
    TcTerm term;
    uint32_t id, next, narrower;
} DepPort;

typedef struct {
    const uint32_t *ids;
    size_t count;
} RuleIds;

static uint32_t rule_id(RuleIds rows, size_t i) {
    return rows.ids ? rows.ids[i] : (uint32_t)i;
}

typedef struct {
    const System *system;
    RuleIds all;
    CettaMamRowIndex carriers, slices;
    DepCarrier *carrier; /* zero holds the non-rigid ports */
    DepSlice *slice;
    DepPort *port;
    uint32_t ncarriers, nslices, nports;
    uint32_t *seen, *ids, epoch;
    size_t count;
    bool broad;
} Dependencies;

static CettaMamRowKey dep_carrier_at(const void *table, uint32_t i) {
    return ((const DepCarrier *)table)[i].key;
}

static CettaMamRowKey dep_slice_at(const void *table, uint32_t i) {
    return ((const DepSlice *)table)[i].key;
}

static void dependencies_free(Dependencies *d) {
    if (!d) return;
    cetta_mam_row_release(&d->carriers);
    cetta_mam_row_release(&d->slices);
    free(d->carrier);
    free(d->slice);
    free(d->port);
    free(d->ids);
    free(d->seen);
    free(d);
}

/* Never discriminate on open, compound or interpreted expressions.
 * A term number is an exact key only in the inspected table. */
static TcTerm dep_literal(const TcTerms *t, TcTerm atom, uint32_t column) {
    if (!column || column >= tc_length(t, atom)) return 0;
    TcTerm value = tc_item(t, atom, column);
    TcKind kind = tc_kind(t, value);
    return kind == TC_SYMBOL || kind == TC_STRING || kind == TC_INTEGER ||
           kind == TC_BIG_INTEGER ? value : 0;
}

static uint32_t dep_find(const Dependencies *d, CettaMamRowKey key) {
    return cetta_mam_row_get(&d->carriers, (CettaMamRowView){d->carrier, dep_carrier_at}, key);
}

/* Prefer a field that has already distinguished two rows. A poor
 * choice only increases the number of overlap checks. */
static bool dep_observe(const System *s, DepSplit *split, TcTerm atom) {
    if (split->separated) return true;
    const TcTerms *t = s->terms;
    uint32_t width = tc_length(t, atom);
    for (uint32_t i = 1; i < width; ++i) {
        if (!inspection(s)) return false;
        TcTerm value = dep_literal(t, atom, i);
        if (!value) continue;
        if (!split->sample) { split->sample = atom; split->column = i; }
        TcTerm other = dep_literal(t, split->sample, i);
        if (other && other != value) {
            split->column = i;
            split->separated = true;
            break;
        }
    }
    return true;
}

static bool dep_add(Dependencies *d, enum DepRole role, uint32_t id, TcTerm atom) {
    const System *s = d->system;
    const TcTerms *t = s->terms;
    if (!inspection(s)) return false;
    uint32_t row = 0;
    if (role == DEP_SAME || rigid_atom(t, atom)) {
        CettaMamRowKey key = role == DEP_SAME
            ? (CettaMamRowKey){1, s->view.rule[id].same, 0} : carrier_key(t, atom);
        row = dep_find(d, key);
        if (!row) {
            row = ++d->ncarriers;
            d->carrier[row].key = key;
            if (!cetta_mam_row_insert(&d->carriers,
                    (CettaMamRowView){d->carrier, dep_carrier_at}, key, row, NULL)) return false;
        }
    }
    DepCarrier *c = &d->carrier[row];
    if (row && role != DEP_SAME && !dep_observe(s, &c->split, atom)) return false;
    uint32_t pos = ++d->nports;
    d->port[pos] = (DepPort){atom, id, c->first[role], 0};
    c->first[role] = pos;
    return true;
}

static bool dep_partition(Dependencies *d) {
    if (!inspections(d->system, d->ncarriers)) return false;
    CettaMamRowView view = {d->slice, dep_slice_at};
    for (uint32_t row = 1; row <= d->ncarriers; ++row) {
        const DepCarrier *c = d->carrier + row;
        if (!c->split.column) continue;
        for (int role = DEP_TAKE; role <= DEP_MAKE; ++role)
            for (uint32_t j = c->first[role]; j; j = d->port[j].next) {
                if (!inspection(d->system)) return false;
                DepPort *p = d->port + j;
                TcTerm value = dep_literal(d->system->terms, p->term, c->split.column);
                CettaMamRowKey key = {row, value, 0};
                uint32_t slice = cetta_mam_row_get(&d->slices, view, key);
                if (!slice) {
                    slice = ++d->nslices;
                    d->slice[slice].key = key;
                    if (!cetta_mam_row_insert(&d->slices, view, key, slice, NULL)) return false;
                }
                p->narrower = d->slice[slice].first[role];
                d->slice[slice].first[role] = j;
            }
    }
    return true;
}

static Dependencies *dependencies_new(const System *s, RuleIds active, bool include_seeds) {
    if (active.count < 8u || s->view.rules >= UINT32_MAX ||
        (include_seeds && s->count >= UINT32_MAX)) return NULL;
    if (!inspections(s, active.count)) return NULL;
    uint64_t total = include_seeds ? s->count : 0;
    for (size_t j = 0; j < active.count; ++j) {
        const TcStoredRule *r = s->view.rule + rule_id(active, j);
        total += UINT64_C(1) + r->takes + r->reads + r->makes + r->check_count;
        if (total >= UINT32_MAX) return NULL;
    }
    if (!inspections(s, total) || !inspections(s, s->view.rules)) return NULL;
    Dependencies *d = calloc(1, sizeof(*d));
    if (!d) return NULL;
    d->system = s;
    d->all = active;
    d->carrier = calloc((size_t)total+1, sizeof(*d->carrier));
    d->slice = calloc((size_t)total+1, sizeof(*d->slice));
    d->port = calloc((size_t)total+1, sizeof(*d->port));
    d->seen = calloc(s->view.rules, sizeof(*d->seen));
    d->ids = calloc(active.count, sizeof(*d->ids));
    bool ok = d->carrier && d->slice && d->port && d->seen && d->ids;
    for (size_t j = 0; ok && j < active.count; ++j) {
        uint32_t i = rule_id(active, j);
        const TcStoredRule *r = s->view.rule + i;
        ok = dep_add(d, DEP_SAME, i, 0);
        for (size_t k = 0; ok && k < r->takes; ++k)
            ok = dep_add(d, DEP_TAKE, i, takes(s,r)[k]);
        for (size_t k = 0; ok && k < r->reads; ++k)
            ok = dep_add(d, DEP_READ, i, reads(s,r)[k]);
        for (size_t k = 0; ok && k < r->makes; ++k)
            ok = dep_add(d, DEP_MAKE, i, makes(s,r)[k]);
        for (size_t k = 0; ok && k < r->check_count; ++k) {
            TcCheck c = check_at(s, r, k);
            if (store_test(c)) ok = dep_add(d, DEP_TEST, i, tested_port(s->terms, c));
        }
    }
    for (size_t j = 0; ok && include_seeds && j < s->count; ++j)
        ok = dep_add(d, DEP_SEED, (uint32_t)j, s->seed[j]);
    if (ok && dep_partition(d)) return d;
    dependencies_free(d);
    return NULL;
}

static void dep_begin(Dependencies *d) {
    d->count = 0;
    d->broad = false;
    if (!++d->epoch) {
        if (!inspections(d->system, d->system->view.rules)) return;
        memset(d->seen, 0, d->system->view.rules * sizeof(*d->seen));
        d->epoch = 1;
    }
}

static void dep_include(Dependencies *d, const uint32_t *first, unsigned mask, bool narrow) {
    for (int role = DEP_TAKE; role < DEP_ROLES; ++role) if (mask & (1u << role))
        for (uint32_t j = first[role]; j; j = narrow ? d->port[j].narrower : d->port[j].next) {
            if (!inspection(d->system)) return;
            uint32_t id = d->port[j].id;
            if (d->seen[id] != d->epoch) {
                d->seen[id] = d->epoch;
                d->ids[d->count++] = id;
            }
        }
}

static void dep_probe(Dependencies *d, TcTerm term, unsigned mask) {
    if (d->broad || !inspection(d->system)) return;
    const TcTerms *t = d->system->terms;
    if (!rigid_atom(t, term)) { d->broad = true; return; }
    uint32_t row = dep_find(d, carrier_key(t, term));
    if (!row) return;
    DepCarrier *c = d->carrier + row;
    TcTerm value = dep_literal(t, term, c->split.column);
    if (!value) {
        dep_include(d, c->first, mask, false);
        return;
    }
    for (int pass = 0; pass < 2; ++pass) {
        uint32_t slice = cetta_mam_row_get(&d->slices,
            (CettaMamRowView){d->slice, dep_slice_at}, (CettaMamRowKey){row, pass ? 0 : value, 0});
        if (slice) dep_include(d, d->slice[slice].first, mask, true);
    }
}

static int dep_declaration_order(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

/* A dense answer can cost more to sort than to inspect in full.
 * Every caller must still check its exact predicate on returned rows. */
static RuleIds dep_rows(Dependencies *d) {
    if (stopped(d->system)) return (RuleIds){0};
    if (d->broad || d->count > d->all.count / 2) return d->all;
    if (!sorting(d->system, d->count)) return (RuleIds){0};
    if (d->count > 1) qsort(d->ids, d->count, sizeof(*d->ids), dep_declaration_order);
    return (RuleIds){d->ids, d->count};
}

static RuleIds dep_readers(Dependencies *d, RuleIds all, const System *s, const TcStoredRule *r) {
    if (!d) return all;
    dep_begin(d);
    unsigned mask = DEP_CONSUMES | DEP_READS | DEP_TESTS;
    if (s->how->store == TC_STORE_SET) mask |= DEP_WRITES;
    dep_include(d, d->carrier[0].first, mask, false);
    for (size_t j = 0; !d->broad && !stopped(s) && j < r->takes; ++j) dep_probe(d, takes(s,r)[j], mask);
    for (size_t j = 0; !d->broad && !stopped(s) && j < r->makes; ++j) dep_probe(d, makes(s,r)[j], mask);
    return dep_rows(d);
}

static RuleIds dep_sources(Dependencies *d, RuleIds all, const System *s, const TcStoredRule *r) {
    if (!d) return all;
    dep_begin(d);
    uint32_t row = dep_find(d, (CettaMamRowKey){1, r->same, 0});
    if (row) dep_include(d, d->carrier[row].first, 1u << DEP_SAME, false);
    for (size_t j = 0; !d->broad && !stopped(s) && j < r->takes; ++j) dep_probe(d, takes(s,r)[j], DEP_WRITES);
    for (size_t j = 0; !d->broad && !stopped(s) && j < r->reads; ++j) dep_probe(d, reads(s,r)[j], DEP_WRITES);
    if (s->how->store == TC_STORE_SET)
        for (size_t j = 0; !d->broad && !stopped(s) && j < r->makes; ++j)
            dep_probe(d, makes(s,r)[j], DEP_CONSUMES | DEP_READS | DEP_WRITES);
    return dep_rows(d);
}
