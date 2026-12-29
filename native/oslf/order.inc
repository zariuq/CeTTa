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

typedef struct { TcTerm head; uint32_t width, field; } Key;
typedef struct { size_t take, level, field; } Driver;
typedef struct {
    const System *system;
    Key *keys;
    size_t nkeys;
    const char **blocked;
    Driver *drivers;
    bool unique_firing;
} Order;

static void order_free(Order *order) {
    free(order->blocked);
    free(order->drivers);
    free(order->keys);
}

static bool rigid_atom(const TcTerms *terms, TcTerm atom) {
    if (dynamic(terms, atom)) return false;
    if (tc_kind(terms, atom) != TC_EXPRESSION) return true;
    if (!tc_length(terms, atom)) return false;
    TcKind head = tc_kind(terms, tc_item(terms, atom, 0));
    return head == TC_SYMBOL || head == TC_STRING;
}

/* A variable occurs directly or is applied to distinct bound arguments.
 * The latter determines its abstraction from the selected occurrence.
 * A local cannot change capture discipline between two patterns. */
static bool captured(const TcTerms *terms, TcTerm term, size_t depth,
                     size_t binders, uint32_t *capture) {
    if (depth > TC_RULE_DEPTH) return false;
    uint32_t n = tc_length(terms, term);
    TcBinderTag kind = tc_binder_tag(terms, term);
    if (kind == TC_BINDER_LAMBDA)
        return n == 2 && captured(terms, tc_item(terms, term, 1), depth+1, binders+1, capture);
    if (kind == TC_BINDER_INDEX)
        return n == 2 && (uint64_t)tc_value(terms, tc_item(terms, term, 1)) < binders;
    uint32_t width = 1;
    if (kind == TC_BINDER_APPLY) {
        if (n < 3 || tc_kind(terms, tc_item(terms, term, 1)) != TC_LOCAL) return false;
        for (uint32_t i = 2; i < n; ++i) {
            TcTerm arg = tc_item(terms, term, i);
            if (tc_binder_tag(terms, arg) != TC_BINDER_INDEX ||
                (uint64_t)tc_value(terms, tc_item(terms, arg, 1)) >= binders) return false;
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
        if (!captured(terms, tc_item(terms, term, i), depth+1, binders, capture)) return false;
    return true;
}

static TcTerm premise(const System *s, const TcStoredRule *r, size_t index) {
    return index < r->takes ? takes(s, r)[index] : reads(s, r)[index-r->takes];
}

static bool determined_outputs(const System *s, const TcStoredRule *r) {
    if (!r->takes || r->tells || r->contextual || r->direction != TC_REWRITE) return false;
    uint32_t *capture = calloc(r->locals ? r->locals : 1, sizeof(*capture));
    if (!capture) return false;
    bool ok = true;
    for (size_t i = 0; ok && i < (size_t)r->takes + r->reads; ++i) {
        TcTerm p = premise(s, r, i);
        ok = rigid_atom(s->terms, p) && captured(s->terms, p, 0, 0, capture);
    }
    for (size_t i = 0; ok && i < r->locals; ++i) ok = capture[i] != 0;
    for (size_t i = 0; ok && i < r->makes; ++i) ok = rigid_atom(s->terms, makes(s, r)[i]);
    free(capture);
    return ok;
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
static bool preserved_key(const System *s, Key key, TcTerm *values) {
    const TcTerms *t = s->terms;
    size_t n = s->count, count = 0;
    const TcTerm *atoms = s->seed;
    bool ok = true;
    for (size_t i = 0; ok && i < n; ++i) if (relation(t, key, atoms[i])) {
        TcTerm field = tc_item(t, atoms[i], key.field);
        if (tc_has_binding(t, field)) ok = false;
        values[count++] = field;
    }
    qsort(values, count, sizeof(*values), term_compare);
    for (size_t i = 1; i < count; ++i) if (values[i-1] == values[i]) ok = false;
    for (size_t i = 0; ok && i < s->view.rules; ++i) {
        const TcStoredRule *r = s->view.rule + i;
        const TcTerm *in = takes(s, r), *out = makes(s, r);
        for (size_t j = 0; j < r->makes; ++j) if (relation(t, key, out[j])) {
            TcTerm value = tc_item(t, out[j], key.field);
            if (tc_has_binding(t, value)) return false;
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

static bool key_known(const Order *o, Key key) {
    for (size_t i = 0; i < o->nkeys; ++i) {
        Key known = o->keys[i];
        if (known.head == key.head && known.width == key.width && known.field == key.field) return true;
    }
    return false;
}

static bool gather_keys(Order *o, TcTerm *values) {
    const System *s = o->system;
    for (size_t i = 0; i < s->view.rules; ++i) {
        const TcStoredRule *r = s->view.rule + i;
        for (size_t j = 0; j < (size_t)r->takes + r->reads; ++j) {
            TcTerm p = premise(s, r, j);
            uint32_t width = tc_length(s->terms, p);
            for (uint32_t k = 1; k < width; ++k) {
                Key key = {tc_item(s->terms, p, 0), width, k};
                if (key_known(o, key) || !preserved_key(s, key, values)) continue;
                if (o->nkeys >= SIZE_MAX / sizeof(Key)) return false;
                Key *keys = realloc(o->keys, (o->nkeys + 1) * sizeof(*keys));
                if (!keys) return false;
                o->keys = keys;
                o->keys[o->nkeys++] = key;
            }
        }
    }
    return true;
}

static bool determined(const TcTerms *t, TcTerm p, const bool *known) {
    if (tc_ground(t, p)) return true;
    if (tc_kind(t, p) == TC_LOCAL) return known[tc_index(t, p)];
    for (uint32_t i = 0; i < tc_length(t, p); ++i)
        if (!determined(t, tc_item(t, p, i), known)) return false;
    return true;
}

static void determine(const TcTerms *t, TcTerm p, bool *known) {
    if (tc_ground(t, p)) return;
    if (tc_kind(t, p) == TC_LOCAL) known[tc_index(t, p)] = true;
    for (uint32_t i = 0; i < tc_length(t, p); ++i) determine(t, tc_item(t, p, i), known);
}

/* Two instances sharing one taken occurrence learn the same bindings
 * from it. Close that set of bindings under the preserved keys. If all
 * locals have then been fixed, any alternatives consume and make the
 * same multisets, including occurrences with repeated values. */
static bool fixes_match(const Order *o, const TcStoredRule *r, TcTerm anchor, bool *fixed) {
    const System *s = o->system;
    const TcTerms *t = s->terms;
    memset(fixed, 0, r->locals * sizeof(*fixed));
    determine(t, anchor, fixed);
    bool changed = true;
    while (changed) {
        changed = false;
        for (size_t j = 0; j < (size_t)r->takes + r->reads; ++j) {
            TcTerm p = premise(s, r, j);
            if (determined(t, p, fixed)) continue;
            for (size_t k = 0; k < o->nkeys; ++k) {
                Key key = o->keys[k];
                if (!relation(t, key, p)) continue;
                TcTerm value = tc_item(t, p, key.field);
                if (tc_has_binding(t, value) || !determined(t, value, fixed)) continue;
                determine(t, p, fixed);
                changed = true;
                break;
            }
        }
    }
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
           overlaps(s->terms, makes(s, writer), writer->makes, takes(s, reader), reader->takes) ||
           overlaps(s->terms, makes(s, writer), writer->makes, reads(s, reader), reader->reads);
}

static const char *obstruction(const System *s, const TcStoredRule *r, const TcStoredRule *q) {
    const TcTerm *in = takes(s, r);
    if (r->same != q->same && overlaps(s->terms, in, r->takes, takes(s, q), q->takes))
        return "competing rules";
    if (overlaps(s->terms, in, r->takes, reads(s, q), q->reads)) return "a read can be consumed";
    for (size_t k = 0; k < q->check_count; ++k) {
        TcCheck c = check_at(s, q, k);
        if (store_test(c) && (overlaps(s->terms, &c.left, 1, in, r->takes) ||
            overlaps(s->terms, &c.left, 1, makes(s, r), r->makes))) return "mutable store test";
    }
    return NULL;
}

static const char *order_prepare(const System *s, Order *o) {
    o->system = s;
    const TcInterpretation *h = s->how;
    if (s->query || h->observe != TC_OBSERVE_OUTCOMES) return "requires final outcomes";
    if (s->all_steps || h->step != TC_STEP_ONE ||
        (h->store != TC_STORE_MULTISET && h->store != TC_STORE_SET) ||
        h->backend != TC_BACKEND_C || h->conditions || h->presentations || h->regions)
        return "requires single firings over a multiset or set";
    if (s->view.contextual || s->view.equations || s->view.halts || s->view.relations ||
        s->view.ports || s->view.collections || s->view.cancellation.outer || s->view.declarations)
        return "requires space rules without context, equations or early stop";
    if (!s->view.rules) return "no rules";
    const TcTerm *atoms = s->seed;
    for (size_t i = 0; i < s->count; ++i) {
        uint32_t range, used;
        if (!tc_ground(s->terms, atoms[i]) || !rigid_atom(s->terms, atoms[i]) ||
            !tc_loose_indices(s->terms, atoms[i], &range, &used) || range)
            return "requires closed initial occurrences";
    }
    for (size_t i = 0; i < s->view.rules; ++i)
        if (!determined_outputs(s, s->view.rule + i)) return "requires determined scoped products";
    /* A missing scratch buffer means unknown. It must not be mistaken
     * for a negative result on just one column or one key. */
    TcTerm *values = calloc(s->count ? s->count : 1, sizeof(*values));
    bool gathered = values && gather_keys(o, values);
    free(values);
    if (!gathered) return "key analysis incomplete";
    o->blocked = calloc(s->view.rules, sizeof(*o->blocked));
    o->drivers = calloc(s->view.rules, sizeof(*o->drivers));
    if (!o->drivers || !o->blocked) return "rank storage unavailable";
    for (size_t i = 0; i < s->view.rules; ++i) {
        const TcStoredRule *r = s->view.rule + i;
        const TcTerm *in = takes(s, r);
        bool *fixed = calloc(r->locals ? r->locals : 1, sizeof(*fixed));
        if (!fixed) return "match analysis incomplete";
        if (h->store == TC_STORE_SET && r->takes != 1)
            o->blocked[i] = "set joins can observe merged inputs";
        for (size_t a = 0; a < r->takes; ++a) {
            if (!fixes_match(o, r, in[a], fixed)) o->blocked[i] = "shared take does not determine the firing";
            for (size_t b = a + 1; b < r->takes; ++b)
                if (in[a] != in[b] && may_meet(s->terms, in[a], in[b]))
                    o->blocked[i] = "overlapping take positions";
        }
        free(fixed);
        for (size_t j = 0; j < s->view.rules; ++j) {
            const TcStoredRule *q = s->view.rule + j;
            const char *why = obstruction(s, r, q);
            if (why) o->blocked[i] = o->blocked[j] = why;
            if (h->store == TC_STORE_SET &&
                overlaps(s->terms, makes(s, r), r->makes, reads(s, q), q->reads))
                o->blocked[j] = "set rule has a mutable read";
        }
    }
    return NULL;
}

static bool proper_part(const TcTerms *t, TcTerm whole, TcTerm part, size_t depth) {
    if (depth >= TC_RULE_DEPTH) return false;
    for (uint32_t i = 0; i < tc_length(t, whole); ++i) {
        TcTerm item = tc_item(t, whole, i);
        if (item == part || proper_part(t, item, part, depth+1)) return true;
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
    for (size_t i = 0; i < s->view.rules; ++i) {
        Driver source = o->drivers[i];
        const TcStoredRule *r = s->view.rule + i;
        if (!source.level) {
            if (enables(s, r, q)) return false;
            if (s->how->store == TC_STORE_SET &&
                (enables(s, q, r) || overlaps(t, makes(s, r), r->makes, makes(s, q), q->makes))) return false;
            continue;
        }
        if (source.level > target.level) continue;
        for (size_t k = 0; k < r->makes; ++k) {
            TcTerm product = makes(s, r)[k];
            if (!may_meet(t, product, choice)) continue;
            if (source.level < target.level || !source.field || !target.field ||
                target.field >= tc_length(t, product)) return false;
            TcTerm input = takes(s, r)[source.take];
            if (!proper_part(t, tc_item(t, input, (uint32_t)source.field),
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
        for (size_t j = 0; j < s->view.rules; ++j) {
            TcTerm choice = takes(s, s->view.rule + j)[o->drivers[j].take];
            if (!may_meet(s->terms, atoms[k], choice)) continue;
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
        const TcStoredRule *r = s->view.rule + i;
        if (!o->drivers[i].level || r->takes != 1 || r->reads || r->same != i ||
            r->check_count || tc_has_binding(s->terms, takes(s, r)[0])) single = false;
    }
    for (size_t j = 0; j < count; ++j) if (o->drivers[j].level) {
        if (!incoming_valid(o, j)) return false;
        selected = true;
    }
    single = single && one_driver(o, s->seed, s->count);
    for (size_t i = 0; single && i < count; ++i) {
        const TcStoredRule *r = s->view.rule + i;
        single = one_driver(o, makes(s, r), r->makes);
    }
    o->unique_firing = single;
    return selected;
}

/* Prefer a take that no remaining rule can make. This choice also covers
 * joins which restore a shared per-key cell but spend independent work.
 * For a recursive residue look for a decreasing constructor field. */
static bool discover_order(Order *o) {
    const System *s = o->system;
    const TcTerms *t = s->terms;
    size_t count = s->view.rules, left = count;
    while (left) {
        size_t before = left;
        for (size_t j = 0; j < count; ++j) if (!o->blocked[j] && !o->drivers[j].level) {
            const TcStoredRule *r = s->view.rule + j;
            for (size_t a = 0; a < r->takes; ++a) {
                TcTerm pattern = takes(s, r)[a];
                bool incoming = false;
                for (size_t i = 0; i < count && !incoming; ++i) if (!o->drivers[i].level) {
                    const TcStoredRule *q = s->view.rule + i;
                    incoming = overlaps(t, makes(s, q), q->makes, &pattern, 1);
                }
                if (!incoming) {
                    o->drivers[j] = (Driver){a, left--, 0};
                    break;
                }
            }
        }
        if (left == before) break;
    }
    for (size_t i = 0; i < count; ++i) if (!o->blocked[i] && !o->drivers[i].level) {
        const TcStoredRule *r = s->view.rule + i;
        bool found = false;
        for (size_t a = 0; !found && a < r->takes; ++a) {
            TcTerm p = takes(s, r)[a];
            for (uint32_t k = 1; !found && k < tc_length(t, p); ++k) {
                TcTerm measure = tc_item(t, p, k);
                bool falls = tc_length(t, measure) != 0;
                for (size_t j = 0; falls && j < r->makes; ++j) {
                    TcTerm product = makes(s, r)[j];
                    if (may_meet(t, product, p) &&
                        (k >= tc_length(t, product) || !proper_part(t, measure, tc_item(t, product, k), 0))) falls = false;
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
        changed = false;
        for (size_t i = 0; i < count; ++i) if (o->drivers[i].level && !incoming_valid(o, i)) {
            o->drivers[i] = (Driver){0};
            changed = true;
        }
    }
    return verify_order(o);
}

static void key_facts(FILE *out, const Order *o) {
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
    size_t selected, chosen_keys, total_keys;
    Key *columns;
    size_t width;
} Schedule;

static void schedule_free(Schedule *plan) {
    free(plan->initial);
    free(plan->prefix);
    free(plan->columns);
    *plan = (Schedule){0};
}

static bool select_order(const Order *o, Schedule *plan) {
    size_t n = o->system->view.rules;
    plan->prefix = calloc(n, sizeof(*plan->prefix));
    if (!plan->prefix) return false;
    for (size_t i = 0; i < n; ++i) {
        plan->prefix[i] = o->drivers[i].level != 0;
        plan->selected += plan->prefix[i];
    }
    return true;
}

/* A compiler submits only driver choices, in rule order. Rebuild the
 * obligations from the borrowed program, including key uniqueness, and
 * check the choices with the same verifier used by external evidence. */
static bool replay_drivers(const System *s, const Driver *drivers, Schedule *plan) {
    Order checked = {0};
    bool ok = !order_prepare(s, &checked);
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

static bool automatic_order(const System *s, Schedule *plan) {
    Order o = {0};
    bool ok = !order_prepare(s, &o) &&
        (discover_order(&o) ? replay_drivers(s, o.drivers, plan) : automatic_keys(s, plan));
    order_free(&o);
    if (!ok) schedule_free(plan);
    return ok;
}

static void order_image(const System *s, FILE *out) {
    Order o = {0};
    const char *why = order_prepare(s, &o);
    key_facts(out, &o);
    if (!why && discover_order(&o)) print_order(out, &o);
    else if (why || !keyed_image(s, out)) {
        if (!why) {
            why = "no checked decreasing driver assignment";
            for (size_t i = 0; i < s->view.rules; ++i) if (o.blocked[i]) { why = o.blocked[i]; break; }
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
            ok = read_keyed(s, source, plan);
        } else ok = read_order(&o, source, plan);
    }
    order_free(&o);
    return ok;
}
