/* Sufficient conditions for replacing a search for final states by any
 * complete run of a prefix. For a multiset the obligations are:
 *
 * 1. If firings share a take, either declaration and all matched values
 *    agree, or the certificate is refused. Otherwise they can be exchanged:
 *    positive reads persist and all store tests see an unchanged slice.
 * 2. Each rule consumes a distinguished occurrence. All new occurrences
 *    that can drive a rule have smaller rank, or the same rank with a
 *    strictly smaller field. This decreases a multiset of well-founded
 *    measures even if one firing makes many new occurrences.
 *
 * The diamond and termination give one normal form for the selected rules.
 * When other rules remain, a selected firing can be commuted to the front
 * of any finite successful execution. No residual firing can wake this
 * prefix. Run the full residual search from the resulting normal form.
 * A residual cycle can be postponed the same way, without assuming
 * fairness. The obligations say nothing about intermediate states,
 * derivation counts, order in a trace or cost.
 *
 * A set can merge the product of one firing with the very next input.
 * Here a selected rule must consume just one element with immutable
 * reads. Assign each element the union of the normal forms of its
 * products, or its singleton if irreducible. The rank makes this
 * recursive definition well founded. The union over a set is unchanged
 * by every selected step, including collisions, and is the terminal set
 * itself at quiescence. Disjoint output sets across the boundary also
 * preserve the set machine's suppression of unchanged firings.
 * Neither replay nor discovery enumerates reachable states. */

typedef TcSlotKey Key;
typedef struct { size_t take, level, field; } Driver;
typedef struct { CettaMamRowKey key; bool preserved; } KeyDecision;
typedef struct {
    const System *system;
    Dependencies *dependencies;
    Key *keys;
    size_t nkeys, key_capacity;
    CettaMamRowIndex columns;
    KeyDecision *decisions;
    size_t ndecisions, capacity;
    const char **blocked;
    Driver *drivers;
    size_t *waiting;   /* positive ports whose carrier cannot be reached */
    uint32_t *active;
    size_t nactive;
    bool unique_firing;
} Order;

static RuleIds active_rules(const Order *o) {
    return (RuleIds){o->active, o->nactive};
}

static void order_free(Order *order) {
    dependencies_free(order->dependencies);
    cetta_mam_row_release(&order->columns);
    free(order->decisions);
    free(order->blocked);
    free(order->drivers);
    free(order->keys);
    free(order->waiting);
    free(order->active);
}

/* A variable occurs directly or is applied to distinct bound arguments.
 * The latter determines its abstraction from the selected occurrence.
 * A local cannot change capture discipline between two patterns. */
static bool captured(const System *s, TcTerm term, size_t depth,
                     size_t binders, uint32_t *capture) {
    if (!inspection(s) || depth > TC_RULE_DEPTH) return false;
    const TcTerms *terms = s->terms;
    uint32_t n = tc_length(terms, term);
    TcBinderTag kind = tc_binder_tag(terms, term);
    if (kind == TC_BINDER_LAMBDA)
        return n == 2 && captured(s, tc_item(terms, term, 1), depth+1, binders+1, capture);
    if (kind == TC_BINDER_INDEX)
        return n == 2 && (uint64_t)tc_value(terms, tc_item(terms, term, 1)) < binders;
    uint32_t width = 1;
    if (kind == TC_BINDER_APPLY) {
        if (n < 3 || tc_kind(terms, tc_item(terms, term, 1)) != TC_LOCAL) return false;
        for (uint32_t i = 2; i < n; ++i) {
            TcTerm arg = tc_item(terms, term, i);
            if (tc_binder_tag(terms, arg) != TC_BINDER_INDEX ||
                (uint64_t)tc_value(terms, tc_item(terms, arg, 1)) >= binders) return false;
            if (!inspections(s, i-1u)) return false;
            for (uint32_t j = 2; j < i; ++j) if (arg == tc_item(terms, term, j)) return false;
        }
        term = tc_item(terms, term, 1);
        width = n - 1;
    } else if (kind != TC_SYNTAX) return false;
    if (tc_kind(terms, term) == TC_LOCAL) {
        uint32_t *slot = &capture[tc_index(terms, term)];
        if (*slot && *slot != width) return false;
        *slot = width;
        return true;
    }
    for (uint32_t i = 0; i < n; ++i)
        if (!captured(s, tc_item(terms, term, i), depth+1, binders, capture)) return false;
    return true;
}

static TcTerm premise(const System *s, const TcStoredRule *r, size_t index) {
    return index < r->takes ? takes(s, r)[index] : reads(s, r)[index-r->takes];
}

static bool determined_outputs(const System *s, const TcStoredRule *r) {
    if (!inspection(s)) return false;
    if (!r->takes || r->tells || r->contextual || r->direction != TC_REWRITE ||
        r->sort || r->target_sort || r->argument_sorts || r->selects || r->assembles)
        return false;
    if (!inspections(s, (uint64_t)r->check_count + r->locals + r->makes)) return false;
    for (size_t i = 0; i < r->check_count; ++i) {
        TcCheckKind kind = check_at(s, r, i).kind;
        if (tc_check_binds(kind) || (unsigned)kind > TC_CHECK_LESS_EQUAL) return false;
    }
    uint32_t *capture = calloc(r->locals ? r->locals : 1, sizeof(*capture));
    if (!capture) return false;
    bool ok = true;
    for (size_t i = 0; ok && i < (size_t)r->takes + r->reads; ++i) {
        TcTerm p = premise(s, r, i);
        ok = rigid_atom(s->terms, p) && captured(s, p, 0, 0, capture);
    }
    for (size_t i = 0; ok && i < r->locals; ++i) ok = capture[i] != 0;
    for (size_t i = 0; ok && i < r->makes; ++i)
        ok = rigid_atom(s->terms, makes(s, r)[i]) && !tc_action_atom(s->terms, makes(s, r)[i]);
    free(capture);
    return ok;
}

/* Saturate possible positive inputs. A carrier visit wakes exactly the
 * waiting ports whose rigid fields can overlap this offer. Each port
 * wakes at most once. Reaching all of a declaration's ports
 * licenses its products as possibilities, never as actual occurrences.
 * Forgetting substitutions, multiplicities and guards is conservative here:
 * the seed and every product have rigid roots, and no active occurrence
 * can install rules. Induction on steps excludes each unreached rule. */
typedef struct { CettaMamRowKey key; size_t first; TcTerm last; DepSplit split; } CarrierWait;
typedef struct { uint32_t rule; TcTerm pattern; size_t next, narrow; bool met; } WaitingPort;
typedef struct { CettaMamRowKey key; size_t first; } WaitingSlice;
typedef struct {
    CettaMamRowIndex carriers, slices;
    CarrierWait *rows;
    WaitingPort *ports;
    WaitingSlice *slice;
} Waiting;

static CettaMamRowKey waiting_key(const void *rows, uint32_t id) {
    return ((const CarrierWait *)rows)[id-1u].key;
}

static CettaMamRowKey waiting_slice(const void *rows, uint32_t id) {
    return ((const WaitingSlice *)rows)[id-1u].key;
}

/* Preserve the unsplit chain for an offer with an unknown field, and
 * as an exact fallback if the secondary index cannot be completed. */
static void split_waiters(const System *s, Waiting *w, uint32_t keys, size_t count) {
    if (!inspections(s, keys)) return;
    const TcTerms *terms = s->terms;
    uint32_t used = 0;
    for (uint32_t i = 0; i < keys; ++i) {
        CarrierWait *row = w->rows + i;
        if (!row->split.separated) continue;
        if (!w->slice && (!inspections(s, count) || !(w->slice = calloc(count, sizeof(*w->slice))))) return;
        CettaMamRowView view = {w->slice, waiting_slice};
        for (size_t j = row->first; j; j = w->ports[j-1].next) {
            if (!inspection(s)) return;
            WaitingPort *port = w->ports + j-1;
            TcTerm value = dep_literal(terms, port->pattern, row->split.column);
            CettaMamRowKey key = {i+1, value, 0};
            uint32_t id = cetta_mam_row_get(&w->slices, view, key);
            if (!id) {
                w->slice[used].key = key;
                id = ++used;
                if (!cetta_mam_row_insert(&w->slices, view, key, id, NULL)) {
                    free(w->slice);
                    w->slice = NULL;
                    return;
                }
            }
            port->narrow = w->slice[id-1].first;
            w->slice[id-1].first = j;
        }
    }
}

static void awaken_list(Order *o, WaitingPort *ports, TcTerm atom, size_t *pending, bool narrow) {
    const System *s = o->system;
    while (*pending) {
        if (!inspection(s)) return;
        WaitingPort *port = ports + (*pending - 1);
        size_t *next = narrow ? &port->narrow : &port->next;
        if (!port->met && !may_meet(s, atom, port->pattern)) {
            pending = next;
            continue;
        }
        *pending = *next;
        if (port->met) continue;
        port->met = true;
        if (!--o->waiting[port->rule]) o->active[o->nactive++] = port->rule;
    }
}

static void awaken(Order *o, Waiting *w, TcTerm atom) {
    const System *s = o->system;
    if (!inspection(s)) return;
    uint32_t number = cetta_mam_row_get(&w->carriers, (CettaMamRowView){w->rows, waiting_key},
                                        carrier_key(s->terms, atom));
    if (!number) return;
    CarrierWait *row = w->rows + number - 1u;
    if (row->last == atom) return;
    row->last = atom;
    TcTerm value = w->slice && row->split.separated ?
        dep_literal(s->terms, atom, row->split.column) : 0;
    if (!value) {
        awaken_list(o, w->ports, atom, &row->first, false);
        return;
    }
    for (int pass = 0; pass < 2; ++pass) {
        uint32_t id = cetta_mam_row_get(&w->slices, (CettaMamRowView){w->slice, waiting_slice},
                                        (CettaMamRowKey){number, pass ? 0 : value, 0});
        if (id) awaken_list(o, w->ports, atom, &w->slice[id-1].first, true);
    }
}

static bool positive_closure(Order *o) {
    const System *s = o->system;
    size_t n = s->view.rules, count = 0;
    if (n > UINT32_MAX || !inspections(s, n)) return false;
    o->active = calloc(n, sizeof(*o->active));
    if (!o->active) return false;
    /* A proof of complete key slices checks the whole rule family.
     * The complementary keys may activate different declarations. */
    if (s->projected) {
        for (size_t i = 0; i < n; ++i) o->active[i] = (uint32_t)i;
        o->nactive = n;
        return true;
    }
    for (size_t i = 0; i < n; ++i) {
        const TcStoredRule *r = s->view.rule + i;
        if (r->takes > UINT32_MAX - count || r->reads > UINT32_MAX - count - r->takes) return false;
        count += (size_t)r->takes + r->reads;
    }
    if (!inspections(s, count)) return false;
    o->waiting = calloc(n, sizeof(*o->waiting));
    CarrierWait *rows = calloc(count, sizeof(*rows));
    WaitingPort *ports = calloc(count, sizeof(*ports));
    Waiting w = {.rows=rows, .ports=ports};
    CettaMamRowView view = {rows, waiting_key};
    bool ok = o->waiting && rows && ports;
    size_t used = 0;
    uint32_t keys = 0;
    for (size_t i = 0; ok && i < n; ++i) {
        const TcStoredRule *r = s->view.rule + i;
        o->waiting[i] = (size_t)r->takes + r->reads;
        for (size_t j = 0; j < o->waiting[i]; ++j) {
            if (!inspection(s)) { ok = false; break; }
            TcTerm pattern = premise(s, r, j);
            CettaMamRowKey key = carrier_key(s->terms, pattern);
            uint32_t id = cetta_mam_row_get(&w.carriers, view, key);
            if (!id) {
                rows[keys].key = key;
                id = ++keys;
                if (!cetta_mam_row_insert(&w.carriers, view, key, id, NULL)) { ok = false; break; }
            }
            CarrierWait *row = rows + id - 1u;
            if (!dep_observe(s, &row->split, pattern)) { ok = false; break; }
            ports[used] = (WaitingPort){.rule=(uint32_t)i, .pattern=pattern, .next=row->first};
            row->first = ++used;
        }
    }
    if (ok) split_waiters(s, &w, keys, count);
    for (size_t i = 0; ok && !stopped(s) && i < s->count; ++i) awaken(o, &w, s->seed[i]);
    for (size_t i = 0; ok && !stopped(s) && i < o->nactive; ++i) {
        const TcStoredRule *r = s->view.rule + o->active[i];
        for (size_t j = 0; !stopped(s) && j < r->makes; ++j) awaken(o, &w, makes(s,r)[j]);
    }
    ok = ok && inspections(s, n);
    /* Proof choices use declaration order, independent of discovery. */
    size_t written = 0;
    for (size_t i = 0; ok && i < n; ++i)
        if (!o->waiting[i]) o->active[written++] = (uint32_t)i;
    cetta_mam_row_release(&w.carriers);
    cetta_mam_row_release(&w.slices);
    free(w.slice);
    free(rows);
    free(ports);
    if (!ok) {
        free(o->waiting);
        o->waiting = NULL;
        return false;
    }
    return written == o->nactive;
}

static bool relation(const TcTerms *terms, Key key, TcTerm atom) {
    return tc_length(terms, atom) == key.width && tc_item(terms, atom, 0) == key.head;
}

static int term_compare(const void *a, const void *b) {
    TcTerm x = *(const TcTerm *)a, y = *(const TcTerm *)b;
    return (x > y) - (x < y);
}

/* At most one occurrence with a given field in this relation. Check the
 * base state, then inject every made key back into the consumed keys of
 * its own rule. Multisets retain duplicates. No programmer assertion,
 * relation name or finite sample of a run is used here. */
static bool preserved_key(const Order *o, Key key, TcTerm *values) {
    const System *s = o->system;
    const TcTerms *t = s->terms;
    size_t n = s->count, count = 0;
    const TcTerm *atoms = s->seed;
    bool ok = true;
    RuleIds writers = active_rules(o);
    Dependencies *d = o->dependencies;
    uint32_t row = d ? dep_find(d, (CettaMamRowKey){0, key.head, key.width}) : 0;
    if (row) {
        const uint32_t *ports = d->carrier[row].first;
        /* Look at the whole carrier. Filtering on one particular
         * field value would miss a duplicate under a different key. */
        for (uint32_t j = ports[DEP_SEED]; ok && j; j = d->port[j].next) {
            if (!inspection(s)) return false;
            TcTerm field = tc_item(t, d->port[j].term, key.field);
            if (tc_has_binding(t, field)) ok = false;
            values[count++] = field;
        }
        dep_begin(d);
        dep_include(d, ports, DEP_WRITES, false);
        writers = dep_rows(d);
    } else {
        for (size_t i = 0; ok && i < n; ++i) {
            if (!inspection(s)) return false;
            if (!relation(t, key, atoms[i])) continue;
            TcTerm field = tc_item(t, atoms[i], key.field);
            if (tc_has_binding(t, field)) ok = false;
            values[count++] = field;
        }
    }
    if (!ok || !sorting(s, count)) return false;
    qsort(values, count, sizeof(*values), term_compare);
    for (size_t i = 1; i < count; ++i) if (values[i-1] == values[i]) ok = false;
    for (size_t i = 0; ok && i < writers.count; ++i) {
        if (!inspection(s)) return false;
        const TcStoredRule *r = s->view.rule + rule_id(writers, i);
        if (!inspections(s, r->makes)) return false;
        const TcTerm *in = takes(s, r), *out = makes(s, r);
        for (size_t j = 0; j < r->makes; ++j) if (relation(t, key, out[j])) {
            TcTerm value = tc_item(t, out[j], key.field);
            if (tc_has_binding(t, value) || !inspections(s, (uint64_t)r->takes + j+1)) return false;
            size_t before = 0, after = 0;
            for (size_t k = 0; k < r->takes; ++k)
                before += relation(t, key, in[k]) && tc_item(t, in[k], key.field) == value;
            for (size_t k = 0; k <= j; ++k)
                after += relation(t, key, out[k]) && tc_item(t, out[k], key.field) == value;
            if (before < after) return false;
        }
    }
    return ok;
}

static CettaMamRowKey column_at(const void *table, uint32_t id) {
    return ((const KeyDecision *)table)[id-1].key;
}

static CettaMamRowKey column_key(Key key) {
    return (CettaMamRowKey){key.field, key.head, key.width};
}

static const KeyDecision *key_decision(const Order *o, Key key) {
    uint32_t id = cetta_mam_row_get(&o->columns,
        (CettaMamRowView){o->decisions, column_at}, column_key(key));
    return id ? &o->decisions[id-1] : NULL;
}

static bool key_known(const Order *o, Key key) {
    if (!inspection(o->system)) return false;
    if (o->dependencies) {
        const KeyDecision *d = key_decision(o, key);
        return d && d->preserved;
    }
    for (size_t i = 0; i < o->nkeys; ++i) {
        if (!inspection(o->system)) return false;
        Key known = o->keys[i];
        if (known.head == key.head && known.width == key.width && known.field == key.field) return true;
    }
    return false;
}

/* A failed test is local to this exact seed and declaration family,
 * just like an established invariant. Neither crosses an edit. */
static bool check_key(Order *o, Key key, TcTerm *values) {
    if (!inspection(o->system)) return false;
    if (o->dependencies ? key_decision(o, key) != NULL : key_known(o, key)) return true;
    bool proved = preserved_key(o, key, values);
    if (stopped(o->system)) return false;
    if (o->dependencies) {
        if (o->ndecisions >= UINT32_MAX) return false;
        if (o->ndecisions == o->capacity) {
            size_t cap = o->capacity ? 2 * o->capacity : 8;
            if (cap <= o->capacity || cap > SIZE_MAX / sizeof(KeyDecision)) return false;
            KeyDecision *next = realloc(o->decisions, cap * sizeof(*next));
            if (!next) return false;
            o->decisions = next;
            o->capacity = cap;
        }
        o->decisions[o->ndecisions++] = (KeyDecision){column_key(key), proved};
        if (!cetta_mam_row_insert(&o->columns, (CettaMamRowView){o->decisions, column_at},
                                  column_key(key), (uint32_t)o->ndecisions, NULL)) return false;
    }
    if (!proved) return true;
    if (o->nkeys == o->key_capacity) {
        size_t cap = o->key_capacity ? 2 * o->key_capacity : 8;
        if (cap <= o->key_capacity || cap > SIZE_MAX / sizeof(Key)) return false;
        Key *keys = realloc(o->keys, cap * sizeof(*keys));
        if (!keys) return false;
        o->keys = keys;
        o->key_capacity = cap;
    }
    o->keys[o->nkeys++] = key;
    return true;
}

static bool gather_keys(Order *o, TcTerm *values) {
    const System *s = o->system;
    for (size_t i = 0; i < o->nactive; ++i) {
        const TcStoredRule *r = s->view.rule + o->active[i];
        size_t inputs = (size_t)r->takes + r->reads;
        if (!inspections(s, inputs + r->check_count)) return false;
        for (size_t j = 0; j < inputs + r->check_count; ++j) {
            TcTerm p;
            if (j < inputs) p = premise(s, r, j);
            else {
                TcCheck c = check_at(s, r, j-inputs);
                if (!store_test(c)) continue;
                p = tested_port(s->terms, c);
                if (!rigid_atom(s->terms, p)) continue;
            }
            uint32_t width = tc_length(s->terms, p);
            for (uint32_t k = 1; k < width; ++k) {
                Key key = {tc_item(s->terms, p, 0), width, k};
                if (!check_key(o, key, values)) return false;
            }
        }
    }
    return true;
}

static bool determined(const System *s, TcTerm p, const bool *known) {
    if (!inspection(s)) return false;
    const TcTerms *t = s->terms;
    if (tc_ground(t, p)) return true;
    if (tc_kind(t, p) == TC_LOCAL) return known[tc_index(t, p)];
    for (uint32_t i = 0; i < tc_length(t, p); ++i)
        if (!determined(s, tc_item(t, p, i), known)) return false;
    return true;
}

static void determine(const System *s, TcTerm p, bool *known) {
    if (!inspection(s)) return;
    const TcTerms *t = s->terms;
    if (tc_ground(t, p)) return;
    if (tc_kind(t, p) == TC_LOCAL) known[tc_index(t, p)] = true;
    for (uint32_t i = 0; !stopped(s) && i < tc_length(t, p); ++i) determine(s, tc_item(t, p, i), known);
}

/* Two instances sharing one taken occurrence learn the same bindings
 * from it. Close that set of bindings under the preserved keys. If all
 * locals have then been fixed, any alternatives consume and make the
 * same multisets, including occurrences with repeated values. */
static bool fixes_match(const Order *o, const TcStoredRule *r, TcTerm anchor, bool *fixed) {
    const System *s = o->system;
    if (!inspections(s, UINT64_C(1) + r->locals)) return false;
    const TcTerms *t = s->terms;
    memset(fixed, 0, r->locals * sizeof(*fixed));
    determine(s, anchor, fixed);
    bool changed = true;
    while (changed && !stopped(s)) {
        changed = false;
        for (size_t j = 0; !stopped(s) && j < (size_t)r->takes + r->reads; ++j) {
            TcTerm p = premise(s, r, j);
            if (determined(s, p, fixed)) continue;
            uint32_t width = tc_length(t, p);
            for (uint32_t k = 1u; !stopped(s) && k < width; ++k) {
                if (!key_known(o, (Key){tc_item(t, p, 0), width, k})) continue;
                TcTerm value = tc_item(t, p, k);
                if (tc_has_binding(t, value) || !determined(s, value, fixed)) continue;
                determine(s, p, fixed);
                changed = true;
                break;
            }
        }
    }
    if (stopped(s)) return false;
    bool ok = true;
    for (size_t i = 0; i < r->locals; ++i) if (!fixed[i]) ok = false;
    return ok;
}

/* A residual rule may consume a product of the chosen rules. That
 * direction is safe. A residual writer of their inputs could wake them
 * again, and an effect on an absence or count could erase an earlier
 * choice, so neither of those admits the cut. */
static bool enables(const System *s, const TcStoredRule *writer, const TcStoredRule *reader) {
    return writer->same == reader->same ||
           overlaps(s, makes(s, writer), writer->makes, takes(s, reader), reader->takes) ||
           overlaps(s, makes(s, writer), writer->makes, reads(s, reader), reader->reads);
}

static const char *obstruction(const System *s, const TcStoredRule *r, const TcStoredRule *q) {
    if (!inspection(s)) return "planning limit";
    const TcTerm *in = takes(s, r);
    if (r->same != q->same && overlaps(s, in, r->takes, takes(s, q), q->takes))
        return "competing rules";
    if (overlaps(s, in, r->takes, reads(s, q), q->reads)) return "a read can be consumed";
    if (!inspections(s, q->check_count)) return "planning limit";
    for (size_t k = 0; k < q->check_count; ++k) {
        TcCheck c = check_at(s, q, k);
        if (store_test(c) && changes_test(s, r, c)) return "mutable store test";
    }
    return NULL;
}

/* Exact take equality is one sufficient witness of the competition
 * above. If every reachable declaration has such a rival, no driver
 * can be selected. A key projection keeps this same declaration family
 * and requires a driver for every member, so it cannot help either.
 * A declaration repeated with the same representative is not a rival.
 * This only shortens automatic discovery. Explicit images still list
 * every pairwise dependency and the independently established keys. */
static bool all_contested(const Order *o) {
    const System *s = o->system;
    if (!s->planning || !s->planning->limit || s->projected ||
        o->nactive < 2 || s->view.rules >= UINT32_MAX) return false;
    TcTermMemo owners = {0};
    bool all = true;
    for (size_t j = 0; all && j < o->nactive; ++j) {
        const TcStoredRule *r = s->view.rule + o->active[j];
        const TcTerm *inputs = takes(s, r);
        if (!inspections(s, r->takes)) { all = false; break; }
        for (size_t k = 0; k < r->takes; ++k) {
            uint32_t first = tc_memo_get(&owners, inputs[k]);
            if (!first) {
                if (!tc_memo_put(&owners, inputs[k], r->same + 1u)) { all = false; break; }
            } else if (first != r->same + 1u)
                tc_memo_replace(&owners, inputs[k], UINT32_MAX);
        }
    }
    for (size_t j = 0; all && j < o->nactive; ++j) {
        const TcStoredRule *r = s->view.rule + o->active[j];
        const TcTerm *inputs = takes(s, r);
        all = false;
        for (size_t k = 0; k < r->takes && inspection(s); ++k)
            if (tc_memo_get(&owners, inputs[k]) == UINT32_MAX) { all = true; break; }
    }
    free(owners.slots);
    return all;
}

static const char *order_prepare(const System *s, Order *o) {
    if (!inspection(s)) return "planning limit";
    o->system = s;
    const TcInterpretation *h = s->how;
    if (s->query || h->observe != TC_OBSERVE_OUTCOMES) return "requires final outcomes";
    const char *blocked = space_step_obstruction(s);
    if (blocked) return blocked;
    if (!s->view.rules) return "no rules";
    const TcTerm *atoms = s->seed;
    for (size_t i = 0; i < s->count; ++i) {
        if (!inspection(s)) return "planning limit";
        if (tc_action_atom(s->terms, atoms[i])) return "active occurrences can install rules";
        if (!closed_seed(s->terms, atoms[i]))
            return "requires closed initial occurrences";
    }
    for (size_t i = 0; i < s->view.rules; ++i)
        if (!determined_outputs(s, s->view.rule + i)) return "requires determined scoped products";
    if (!positive_closure(o)) return "input analysis incomplete";
    if (all_contested(o)) return "competing rules";
    if (stopped(s)) return "planning limit";
    o->dependencies = dependencies_new(s, active_rules(o), true);
    if (!inspections(s, s->count)) return "planning limit";
    /* A missing scratch buffer means unknown. It must not be mistaken
     * for a negative result on just one column or one key. */
    TcTerm *values = calloc(s->count ? s->count : 1, sizeof(*values));
    bool gathered = values && gather_keys(o, values);
    free(values);
    if (!gathered) return "key analysis incomplete";
    if (!inspections(s, s->view.rules)) return "planning limit";
    o->blocked = calloc(s->view.rules, sizeof(*o->blocked));
    o->drivers = calloc(s->view.rules, sizeof(*o->drivers));
    if (!o->drivers || !o->blocked) return "rank storage unavailable";
    for (size_t i = 0; i < s->view.rules; ++i) {
        if (o->waiting && o->waiting[i]) {
            o->blocked[i] = "unreachable positive input";
            continue;
        }
        const TcStoredRule *r = s->view.rule + i;
        const TcTerm *in = takes(s, r);
        bool *fixed = calloc(r->locals ? r->locals : 1, sizeof(*fixed));
        if (!fixed) return "match analysis incomplete";
        if (h->store == TC_STORE_SET && r->takes != 1)
            o->blocked[i] = "set joins can observe merged inputs";
        for (size_t a = 0; !stopped(s) && a < r->takes; ++a) {
            if (!fixes_match(o, r, in[a], fixed)) o->blocked[i] = "shared take does not determine the firing";
            if (!inspections(s, r->takes-a-1)) break;
            for (size_t b = a + 1; !stopped(s) && b < r->takes; ++b)
                if (in[a] != in[b] && may_meet(s, in[a], in[b]))
                    o->blocked[i] = "overlapping take positions";
        }
        free(fixed);
        if (stopped(s)) return "planning limit";
        RuleIds readers = dep_readers(o->dependencies, active_rules(o), s, r);
        for (size_t other = 0; !stopped(s) && other < readers.count; ++other) {
            size_t j = rule_id(readers, other);
            const TcStoredRule *q = s->view.rule + j;
            const char *why = obstruction(s, r, q);
            if (why) o->blocked[i] = o->blocked[j] = why;
            if (h->store == TC_STORE_SET &&
                overlaps(s, makes(s, r), r->makes, reads(s, q), q->reads))
                o->blocked[j] = "set rule has a mutable read";
        }
        if (stopped(s)) return "planning limit";
    }
    return NULL;
}

static bool proper_part(const System *s, TcTerm whole, TcTerm part, size_t depth) {
    const TcTerms *t = s->terms;
    if (depth >= TC_RULE_DEPTH || !inspection(s)) return false;
    for (uint32_t i = 0; !stopped(s) && i < tc_length(t, whole); ++i) {
        TcTerm item = tc_item(t, whole, i);
        if (item == part || proper_part(s, item, part, depth+1)) return true;
    }
    return false;
}

/* An occurrence is measured by the maximum over its possible driver
 * roles. The same rule's different stages can give one role a decreasing
 * structural parameter. A beta step is never counted as structural descent. */
/* A zero level marks a residual rule. A selected rule must have a
 * valid driver and all its potential enablers inside the prefix. */
static bool descriptor(const Order *o, size_t i) {
    const System *s = o->system;
    if (!inspection(s)) return false;
    Driver d = o->drivers[i];
    const TcStoredRule *r = s->view.rule + i;
    if (!d.level) return d.take == 0 && d.field == 0;
    if (o->blocked[i] || d.take >= r->takes || d.level > s->view.rules) return false;
    return !d.field || (!tc_terms_have_binding(s->terms) &&
                        d.field < tc_length(s->terms, takes(s, r)[d.take]));
}

/* All descriptors have been checked before looking up the selected
 * positions. Residual rules are allowed to diverge and branch. */
static bool incoming_valid(const Order *o, size_t j) {
    const System *s = o->system;
    const TcTerms *t = s->terms;
    Driver target = o->drivers[j];
    const TcStoredRule *q = s->view.rule + j;
    TcTerm choice = takes(s, q)[target.take];
    RuleIds sources = dep_sources(o->dependencies, active_rules(o), s, q);
    if (stopped(s)) return false;
    for (size_t row = 0; row < sources.count; ++row) {
        size_t i = rule_id(sources, row);
        if (!inspection(s)) return false;
        Driver source = o->drivers[i];
        const TcStoredRule *r = s->view.rule + i;
        if (!source.level) {
            if (enables(s, r, q)) return false;
            if (s->how->store == TC_STORE_SET &&
                (enables(s, q, r) || overlaps(s, makes(s, r), r->makes, makes(s, q), q->makes))) return false;
            continue;
        }
        if (source.level > target.level) continue;
        for (size_t k = 0; k < r->makes; ++k) {
            TcTerm product = makes(s, r)[k];
            if (!may_meet(s, product, choice)) continue;
            if (source.level < target.level || !source.field || !target.field ||
                target.field >= tc_length(t, product)) return false;
            TcTerm input = takes(s, r)[source.take];
            if (!proper_part(s, tc_item(t, input, (uint32_t)source.field),
                             tc_item(t, product, (uint32_t)target.field), 0)) return false;
        }
    }
    return true;
}

/* A separate, stronger conclusion. Only one actionable occurrence can
 * exist and it determines one unguarded firing without alternative reads.
 * A unique successor alone would not prove this. */
static bool one_driver(const Order *o, const TcTerm *atoms, size_t n) {
    const System *s = o->system;
    bool seen = false;
    for (size_t k = 0; k < n; ++k) {
        if (!inspection(s)) return false;
        RuleIds targets = active_rules(o);
        if (o->dependencies) {
            dep_begin(o->dependencies);
            dep_probe(o->dependencies, atoms[k], DEP_CONSUMES);
            targets = dep_rows(o->dependencies);
        }
        for (size_t row = 0; row < targets.count; ++row) {
            size_t j = rule_id(targets, row);
            if (!inspection(s)) return false;
            TcTerm choice = takes(s, s->view.rule + j)[o->drivers[j].take];
            if (!may_meet(s, atoms[k], choice)) continue;
            if (seen) return false;
            seen = true;
            break;
        }
    }
    return true;
}

static bool verify_order(Order *o) {
    const System *s = o->system;
    size_t count = s->view.rules;
    bool single = true, selected = false;
    for (size_t i = 0; i < count; ++i) {
        if (!descriptor(o, i)) return false;
        if (o->waiting && o->waiting[i]) continue;
        const TcStoredRule *r = s->view.rule + i;
        if (!o->drivers[i].level || r->takes != 1 || r->reads || r->same != i ||
            r->check_count || tc_has_binding(s->terms, takes(s, r)[0])) single = false;
    }
    if (!inspections(s, count)) return false;
    for (size_t j = 0; j < count; ++j) if (o->drivers[j].level) {
        if (!incoming_valid(o, j)) return false;
        selected = true;
    }
    single = single && one_driver(o, s->seed, s->count);
    for (size_t i = 0; single && i < o->nactive; ++i) {
        const TcStoredRule *r = s->view.rule + o->active[i];
        single = one_driver(o, makes(s, r), r->makes);
    }
    o->unique_firing = single;
    /* A closed seed with no reachable positive port family is already
     * terminal. Its all-null descriptor is specific to this seed. */
    return !stopped(s) && (selected || !o->nactive);
}

static bool rank_before(void *planning, uint32_t a, uint32_t b, int *order) {
    if (!charge_planning(planning, 1)) return false;
    *order = (a > b) - (a < b);
    return true;
}

typedef struct { Planning *planning; uint32_t slot; } RankCursor;

static bool rank_cursor(void *key, uint32_t slot, int *order) {
    RankCursor *cursor = key;
    return rank_before(cursor->planning, slot, cursor->slot, order);
}

static bool rank_include(const System *s, CettaOrder *ready, uint32_t i) {
    return cetta_order_holds(ready, i) || cetta_order_insert(ready, i, rank_before, s->planning);
}

/* Count one producer per take, irrespective of how many products could
 * supply it. Removing that producer visits exactly the same candidates.
 * A blocked declaration is still a producer and never leaves the set. */
static bool rank_edges(Order *o, uint32_t i, uint32_t **pending, CettaOrder *retiring) {
    const System *s = o->system;
    Dependencies *d = o->dependencies;
    const TcStoredRule *writer = s->view.rule + i;
    dep_begin(d);
    for (size_t j = 0; !d->broad && !stopped(s) && j < writer->makes; ++j)
        dep_probe(d, makes(s, writer)[j], DEP_CONSUMES);
    RuleIds readers = dep_rows(d);
    if (!inspections(s, readers.count)) return false;
    for (size_t j = 0; j < readers.count; ++j) {
        uint32_t k = rule_id(readers, j);
        if (o->blocked[k] || o->drivers[k].level) continue;
        const TcStoredRule *reader = s->view.rule + k;
        for (size_t a = 0; a < reader->takes; ++a) {
            if (!inspection(s)) return false;
            if (!overlaps(s, makes(s, writer), writer->makes, takes(s, reader)+a, 1)) continue;
            uint32_t *n = pending[k] + a;
            if (!retiring) ++*n;
            else if (!*n || (!--*n && !rank_include(s, retiring, k))) return false;
        }
    }
    return true;
}

/* A queue of ready declarations in exactly the original pass order.
 * A declaration becoming ready behind the cursor waits until wrap.
 * This keeps driver choices reproducible even for reversed chains,
 * without materializing a quadratic edge table. */
static bool rank_indexed(Order *o, size_t *left) {
    const System *s = o->system;
    size_t n = s->view.rules, count = 0;
    if (!inspections(s, n)) return false;
    CettaOrder ready = CETTA_ORDER_EMPTY;
    uint32_t **pending = calloc(n, sizeof(*pending));
    for (size_t j = 0; j < o->nactive; ++j) count += s->view.rule[o->active[j]].takes;
    if (!inspections(s, count)) { free(pending); return false; }
    uint32_t *counts = calloc(count, sizeof(*counts));
    bool ok = pending && counts && cetta_order_reserve(&ready, n);
    size_t offset = 0;
    for (size_t j = 0; ok && j < o->nactive; ++j) {
        uint32_t i = o->active[j];
        pending[i] = counts + offset;
        offset += s->view.rule[i].takes;
    }
    for (size_t j = 0; ok && j < o->nactive; ++j)
        ok = rank_edges(o, o->active[j], pending, NULL);
    for (size_t j = 0; ok && j < o->nactive; ++j) {
        uint32_t i = o->active[j];
        if (o->blocked[i]) continue;
        for (size_t a = 0; a < s->view.rule[i].takes; ++a) if (!pending[i][a]) {
            ok = rank_include(s, &ready, i);
            break;
        }
    }
    RankCursor cursor = {.planning=s->planning};
    while (ok && ready.count) {
        uint32_t i;
        if (!cetta_order_lower_bound(&ready, rank_cursor, &cursor, &i)) { ok = false; break; }
        if (i == CETTA_ORDER_NONE) i = cetta_order_least(&ready);
        cetta_order_remove(&ready, i);
        cursor.slot = i+1;
        size_t a = 0;
        while (a < s->view.rule[i].takes && pending[i][a]) ++a;
        if (a == s->view.rule[i].takes || !*left) { ok = false; break; }
        o->drivers[i] = (Driver){a, (*left)--, 0};
        ok = rank_edges(o, i, pending, &ready);
    }
    free(ready.nodes);
    free(counts);
    free(pending);
    return ok;
}

/* Prefer a take that no remaining rule can make. This choice also covers
 * joins which restore a shared per-key cell but spend independent work.
 * For a recursive residue look for a decreasing constructor field. */
static bool discover_order(Order *o) {
    const System *s = o->system;
    const TcTerms *t = s->terms;
    size_t count = s->view.rules, left = o->nactive;
    bool ranked = o->dependencies && rank_indexed(o, &left);
    if (stopped(s)) return false;
    if (!ranked) {
        memset(o->drivers, 0, count * sizeof(*o->drivers));
        left = o->nactive;
    }
    while (!ranked && left) {
        if (!inspections(s, count)) return false;
        size_t before = left;
        for (size_t j = 0; j < count; ++j) if (!o->blocked[j] && !o->drivers[j].level) {
            const TcStoredRule *r = s->view.rule + j;
            for (size_t a = 0; a < r->takes; ++a) {
                TcTerm pattern = takes(s, r)[a];
                bool incoming = false;
                for (size_t row = 0; row < o->nactive && !incoming; ++row) {
                    size_t i = o->active[row];
                    if (!inspection(s)) return false;
                    if (o->drivers[i].level) continue;
                    const TcStoredRule *q = s->view.rule + i;
                    incoming = overlaps(s, makes(s, q), q->makes, &pattern, 1);
                }
                if (!incoming) {
                    o->drivers[j] = (Driver){a, left--, 0};
                    break;
                }
            }
        }
        if (left == before) break;
    }
    if (!inspections(s, count)) return false;
    for (size_t i = 0; i < count; ++i) if (!o->blocked[i] && !o->drivers[i].level) {
        const TcStoredRule *r = s->view.rule + i;
        bool found = false;
        for (size_t a = 0; !found && a < r->takes; ++a) {
            TcTerm p = takes(s, r)[a];
            for (uint32_t k = 1; !found && k < tc_length(t, p); ++k) {
                if (!inspection(s)) return false;
                TcTerm measure = tc_item(t, p, k);
                bool falls = tc_length(t, measure) != 0;
                for (size_t j = 0; falls && j < r->makes; ++j) {
                    TcTerm product = makes(s, r)[j];
                    if (may_meet(s, product, p) &&
                        (k >= tc_length(t, product) || !proper_part(s, measure, tc_item(t, product, k), 0))) falls = false;
                }
                if (falls) {
                    o->drivers[i] = (Driver){a, left, k};
                    found = true;
                }
            }
        }
    }
    /* Stop at a boundary closed under all predecessors. Demoting one
     * consumer may force its own customers back into ordinary search. */
    for (size_t i = 0; i < count; ++i)
        if (!descriptor(o, i)) o->drivers[i] = (Driver){0};
    bool changed = true;
    while (changed) {
        if (!inspections(s, count)) return false;
        changed = false;
        for (size_t i = 0; !stopped(s) && i < count; ++i) if (o->drivers[i].level && !incoming_valid(o, i)) {
            o->drivers[i] = (Driver){0};
            changed = true;
        }
    }
    return verify_order(o);
}

static void key_facts(FILE *out, const Order *o) {
    if (o->waiting && o->nactive < o->system->view.rules) {
        fputs(",\"unreachable_rules\":[", out);
        bool first = true;
        for (size_t i = 0; i < o->system->view.rules; ++i) if (o->waiting[i]) {
            fprintf(out, "%s%zu", first ? "" : ",", i);
            first = false;
        }
        fputc(']', out);
    }
    fputs(",\"at_most_one_per_key\":[", out);
    for (size_t i = 0; i < o->nkeys; ++i) {
        Key key = o->keys[i];
        if (i) fputc(',', out);
        fprintf(out, "{\"argument\":%u", key.field-1);
        head_fields(out, o->system->terms, key.head, key.width-1);
        fputc('}', out);
    }
    fputc(']', out);
}

static void order_header(const System *s, FILE *out) {
    const char *law = s->how->store == TC_STORE_SET ? "unary-set-terminal/1" : "independent-terminal/1";
    fprintf(out, ",\"order_proof\":{\"law\":\"%s\",\"drivers\":[", law);
}


static void print_order(FILE *out, const Order *o) {
    order_header(o->system, out);
    for (size_t i = 0; i < o->system->view.rules; ++i) {
        Driver d = o->drivers[i];
        if (i) fputc(',', out);
        if (d.level) fprintf(out, "[%zu,%zu,%zu]", d.take, d.level, d.field);
        else fputs("null", out);
    }
    fprintf(out, "],\"at_most_one_firing\":%s}", o->unique_firing ? "true" : "null");
}

static bool match_keys(OslfEvidence *source, const Order *o) {
    char *data = NULL;
    size_t length = 0;
    FILE *out = open_memstream(&data, &length);
    if (!out) return false;
    key_facts(out, o);
    bool ok = !fclose(out) && evidence_prefix(source, data, length);
    free(data);
    return ok;
}

typedef struct {
    bool *prefix, *initial;
    uint32_t *active;
    size_t nactive;
    size_t selected, chosen_keys, total_keys;
    Key *columns;
    size_t width;
    Key *slots;
    uint32_t nslots;
} Schedule;

static void schedule_free(Schedule *plan) {
    free(plan->active);
    free(plan->initial);
    free(plan->prefix);
    free(plan->columns);
    free(plan->slots);
    *plan = (Schedule){0};
}

static bool select_order(const Order *o, Schedule *plan) {
    size_t n = o->system->view.rules;
    if (!inspections(o->system, o->nactive)) return false;
    if (o->nactive < n) {
        plan->active = calloc(o->nactive ? o->nactive : 1, sizeof(*plan->active));
        if (!plan->active) return false;
        memcpy(plan->active, o->active, o->nactive * sizeof(*plan->active));
    }
    plan->nactive = o->nactive;
    plan->prefix = calloc(o->nactive ? o->nactive : 1, sizeof(*plan->prefix));
    if (!plan->prefix) return false;
    bool indexed = false;
    for (size_t i = 0; i < o->nactive; ++i) {
        plan->prefix[i] = o->drivers[o->active[i]].level != 0;
        plan->selected += plan->prefix[i];
        const TcStoredRule *r = o->system->view.rule + o->active[i];
        if (!plan->prefix[i]) continue;
        if ((size_t)r->takes + r->reads > 1) indexed = true;
        for (size_t j = 0; !indexed && j < r->check_count; ++j) {
            if (!inspection(o->system)) return false;
            TcCheck c = check_at(o->system, r, j);
            if (!store_test(c)) continue;
            const TcTerms *terms = o->system->terms;
            TcTerm port = tested_port(terms, c);
            uint32_t width = tc_length(terms, port);
            for (uint32_t k = 1; !indexed && !stopped(o->system) && k < width; ++k)
                indexed = key_known(o, (Key){tc_item(terms, port, 0), width, k}) &&
                    !tc_has_binding(terms, tc_item(terms, port, k));
        }
    }
    if (indexed && o->nkeys && o->nkeys <= UINT32_MAX) {
        if (!inspections(o->system, o->nkeys)) return false;
        plan->slots = calloc(o->nkeys, sizeof(*plan->slots));
        if (!plan->slots) return false;
        memcpy(plan->slots, o->keys, o->nkeys * sizeof(*plan->slots));
        plan->nslots = (uint32_t)o->nkeys;
    }
    return true;
}

/* A compiler submits only driver choices, in rule order. Rebuild the
 * obligations from the borrowed program, including key uniqueness, and
 * check the choices with the same verifier used by external evidence. */
static bool replay_drivers(const System *s, const Driver *drivers, Schedule *plan) {
    Order checked = {0};
    bool ok = !order_prepare(s, &checked) && inspections(s, s->view.rules);
    if (ok) {
        memcpy(checked.drivers, drivers, s->view.rules * sizeof(*drivers));
        ok = verify_order(&checked) && select_order(&checked, plan);
    }
    order_free(&checked);
    return ok;
}

/* Replay reads the supplied ranks. It only checks the local obligations
 * and the induced order, without repeating the driver's search. */
static bool read_order(Order *o, OslfEvidence *source, Schedule *plan) {
    const System *s = o->system;
    char *data = NULL;
    size_t length = 0;
    FILE *out = open_memstream(&data, &length);
    if (!out) return false;
    order_header(s, out);
    bool ok = !fclose(out) && evidence_prefix(source, data, length);
    free(data);
    for (size_t i = 0; ok && i < s->view.rules; ++i) {
        Driver *d = o->drivers + i;
        if (i && !evidence_char(source, ',')) return false;
        if (evidence_prefix(source, "null", 4)) continue;
        ok = evidence_char(source, '[') &&
             evidence_nat(source, &d->take) && evidence_char(source, ',') &&
             evidence_nat(source, &d->level) && d->level && evidence_char(source, ',') &&
             evidence_nat(source, &d->field) && evidence_char(source, ']');
    }
    if (!ok || !verify_order(o)) return false;
    const char *end = o->unique_firing ? "],\"at_most_one_firing\":true}" : "],\"at_most_one_firing\":null}";
    return evidence_prefix(source, end, strlen(end)) && select_order(o, plan);
}

#include "key_order.inc"

/* A dead declaration can mention a mutable carrier and still contribute
 * no write to it. Run the independent-key check over exactly the
 * positively reachable declarations. Keep the original occurrence and
 * operand tables, and renumber interchangeable rules in source order. */
static bool active_keys(Order *o, FILE *image, OslfEvidence *source, Schedule *plan) {
    System part = *o->system;
    TcStoredRule *rows = NULL;
    if (stopped(&part)) return false;
    if (o->nactive < part.view.rules) {
        if (!inspections(&part, part.view.rules)) return false;
        rows = calloc(o->nactive, sizeof(*rows));
        uint32_t *position = calloc(part.view.rules, sizeof(*position));
        if (!rows || !position) { free(rows); free(position); return false; }
        bool ok = true;
        for (size_t i = 0; i < o->nactive; ++i) {
            uint32_t old = o->active[i];
            position[old] = (uint32_t)i + 1u;
            rows[i] = part.view.rule[old];
            if (rows[i].same > old || !position[rows[i].same]) { ok = false; break; }
            rows[i].same = position[rows[i].same] - 1u;
        }
        free(position);
        if (!ok) { free(rows); return false; }
        part.view.rule = rows;
        part.view.rules = o->nactive;
    }
    bool ok = image ? keyed_image(&part, image) : source ? read_keyed(&part, source, plan)
                                                        : automatic_keys(&part, plan);
    if (ok && rows && plan) {
        plan->active = o->active;
        o->active = NULL;
    }
    free(rows);
    return ok;
}

static bool automatic_order(const System *s, Schedule *plan) {
    Order o = {0};
    bool ok = !order_prepare(s, &o) &&
        (discover_order(&o) ? replay_drivers(s, o.drivers, plan) : active_keys(&o, NULL, NULL, plan)) &&
        !stopped(s);
    order_free(&o);
    if (!ok) schedule_free(plan);
    return ok;
}

static void order_image(const System *s, FILE *out) {
    Order o = {0};
    const char *why = order_prepare(s, &o);
    key_facts(out, &o);
    if (!why && discover_order(&o)) print_order(out, &o);
    else if (why || !active_keys(&o, out, NULL, NULL)) {
        if (!why) {
            why = "no checked decreasing driver assignment";
            for (size_t i = 0; i < o.nactive; ++i)
                if (o.blocked[o.active[i]]) { why = o.blocked[o.active[i]]; break; }
        }
        fputs(",\"order_proof\":null,\"reason\":", out);
        oslf_json(out, why);
    }
    order_free(&o);
}

static bool order_check(const System *s, OslfEvidence *source, Schedule *plan) {
    Order o = {0};
    bool ok = !order_prepare(s, &o) && match_keys(source, &o);
    if (ok) {
        OslfEvidence probe = *source;
        if (evidence_prefix(&probe, keyed_law, sizeof(keyed_law) - 1)) {
            *source = probe;
            ok = active_keys(&o, NULL, source, plan);
        } else ok = read_order(&o, source, plan);
    }
    order_free(&o);
    return ok;
}
