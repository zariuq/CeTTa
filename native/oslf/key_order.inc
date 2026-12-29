/* Factoring occurrences of the same rule by a preserved key.
 *
 * A carrier is mutable if any rule takes or makes it. Every mutable
 * operand of one rule, including reads and store tests, must expose
 * the very same expression in its chosen column. A take determines
 * that expression. Initially it is closed and binder-free. No product
 * can change it, so this remains true after arbitrary substitutions.
 * Read-only carriers are shared by all groups. No occurrence is copied
 * when the normal form is reunited with the remaining groups.
 *
 * The certificate names whole keys. We reconstruct membership from the
 * actual seed and recheck the complete selected subsystem with the
 * ordinary order checker. In particular a racing key may not lose even
 * one of its occurrences by being split across two subproblems. */
static const char keyed_law[] = ",\"order_proof\":{\"law\":\"preserved-key/1\",\"columns\":[";
static const char substore[] = ",\"substore\":{\"scope\":\"selected-keys\"";

typedef struct { size_t carrier; TcTerm atom; } Operand;
typedef struct {
    Key *columns;
    size_t width;
    Operand *operands;
    size_t *offset;
    TcTerm *keys, *seed;
    size_t *owner, groups;
    bool *chosen;
    bool allocation_failed;
} Partition;

static void partition_free(Partition *p) {
    free(p->columns);
    free(p->operands);
    free(p->offset);
    free(p->keys);
    free(p->seed);
    free(p->owner);
    free(p->chosen);
}

static size_t column_of(const Partition *p, const TcTerms *terms, TcTerm atom) {
    for (size_t j = 0; j < p->width; ++j)
        if (relation(terms, p->columns[j], atom)) return j;
    return SIZE_MAX;
}

/* Index actual declarations. A mutable carrier without a field cannot be
 * partitioned. A dynamic test could inspect any mutable carrier. */
static bool operands(const System *s, Partition *p) {
    const TcTerms *t = s->terms;
    if (s->count < 2 || s->view.terms > SIZE_MAX - s->view.checks) return false;
    p->columns = calloc(s->view.terms, sizeof(*p->columns));
    p->offset = calloc(s->view.rules + 1, sizeof(*p->offset));
    p->operands = calloc(s->view.terms + s->view.checks, sizeof(*p->operands));
    if (!p->columns || !p->offset || !p->operands) {
        p->allocation_failed = true;
        return false;
    }
    for (size_t i = 0; i < s->view.rules; ++i) {
        const TcStoredRule *r = s->view.rule + i;
        for (size_t j = 0; j < (size_t)r->takes + r->makes; ++j) {
            TcTerm atom = j < r->takes ? takes(s, r)[j] : makes(s, r)[j-r->takes];
            uint32_t width = tc_length(t, atom);
            if (width < 2 || !rigid_atom(t, atom)) return false;
            if (column_of(p, t, atom) == SIZE_MAX)
                p->columns[p->width++] = (Key){tc_item(t, atom, 0), width, 0};
        }
    }
    size_t n = 0;
    for (size_t i = 0; i < s->view.rules; ++i) {
        const TcStoredRule *r = s->view.rule + i;
        p->offset[i] = n;
        size_t used = (size_t)r->takes + r->reads + r->makes;
        for (size_t j = 0; j < used + r->check_count; ++j) {
            TcTerm atom;
            if (j < used) atom = s->view.term[r->terms+j]; /* tells were excluded */
            else {
                TcCheck c = check_at(s, r, j-used);
                if (!store_test(c)) continue;
                atom = c.left;
                if (!rigid_atom(t, atom)) return false;
            }
            size_t k = column_of(p, t, atom);
            if (k != SIZE_MAX) p->operands[n++] = (Operand){k, atom};
        }
        if (n == p->offset[i]) return false;
    }
    p->offset[s->view.rules] = n;
    return true;
}

/* Discovery prefers a direct rule variable. Replay does not search for
 * columns. It accepts any assignment that satisfies the equations below. */
static bool discover_columns(const System *s, Partition *p) {
    const TcTerms *t = s->terms;
    uint32_t *trial = calloc(p->width, sizeof(*trial));
    if (!trial) { p->allocation_failed = true; return false; }
    for (size_t i = 0; i < s->view.rules; ++i) {
        size_t start = p->offset[i], end = p->offset[i+1];
        TcTerm anchor = p->operands[start].atom;
        bool assigned = false;
        for (int pass = 0; pass < 2 && !assigned; ++pass) {
            for (uint32_t j = 1; j < tc_length(t, anchor) && !assigned; ++j) {
                TcTerm key = tc_item(t, anchor, j);
                if (tc_has_binding(t, key) || ((tc_kind(t, key) == TC_LOCAL) != (pass == 0))) continue;
                for (size_t c = 0; c < p->width; ++c) trial[c] = p->columns[c].field;
                bool common = true;
                for (size_t k = start; k < end && common; ++k) {
                    Operand op = p->operands[k];
                    uint32_t field = trial[op.carrier];
                    if (!field) {
                        for (uint32_t a = 1; a < tc_length(t, op.atom); ++a) {
                            if (key == tc_item(t, op.atom, a)) { field = a; break; }
                        }
                    }
                    common = field && tc_item(t, op.atom, field) == key;
                    trial[op.carrier] = field;
                }
                if (common) {
                    for (size_t c = 0; c < p->width; ++c) p->columns[c].field = trial[c];
                    assigned = true;
                }
            }
        }
        if (!assigned) { free(trial); return false; }
    }
    free(trial);
    return true;
}

/* The key-preservation obligation. In particular, applying a received
 * function to the input key is not a copy of that key. */
static bool preserved_columns(const System *s, const Partition *p) {
    for (size_t j = 0; j < p->width; ++j)
        if (!p->columns[j].field || p->columns[j].field >= p->columns[j].width) return false;
    for (size_t i = 0; i < s->view.rules; ++i) {
        TcTerm key = 0;
        for (size_t j = p->offset[i]; j < p->offset[i+1]; ++j) {
            Operand op = p->operands[j];
            TcTerm value = tc_item(s->terms, op.atom, p->columns[op.carrier].field);
            if ((key && key != value) || tc_has_binding(s->terms, value)) return false;
            key = value;
        }
    }
    return true;
}

/* Group numbers follow first occurrence, independent of the order
 * of the hash buckets. The array itself owns the term handles. */
static CettaMamRowKey seed_key(const void *store, uint32_t number) {
    const TcTerm *keys = store;
    return (CettaMamRowKey){0, keys[number-1], 0};
}

static bool group_seed(const System *s, Partition *p) {
    if (!preserved_columns(s, p)) return false;
    p->keys = calloc(s->count, sizeof(*p->keys));
    p->owner = calloc(s->count, sizeof(*p->owner));
    p->chosen = calloc(s->count, sizeof(*p->chosen));
    p->seed = calloc(s->count, sizeof(*p->seed));
    if (!p->keys || !p->owner || !p->chosen || !p->seed) {
        p->allocation_failed = true;
        return false;
    }
    CettaMamRowIndex groups = {0};
    CettaMamRowView view = {p->keys, seed_key};
    for (size_t i = 0; i < s->count; ++i) {
        TcTerm atom = s->seed[i];
        size_t c = column_of(p, s->terms, atom);
        if (c == SIZE_MAX) { p->owner[i] = SIZE_MAX; continue; }
        TcTerm value = tc_item(s->terms, atom, p->columns[c].field);
        if (tc_has_binding(s->terms, value)) {
            cetta_mam_row_release(&groups);
            return false;
        }
        CettaMamRowKey key = {0, value, 0};
        uint32_t group = cetta_mam_row_get(&groups, view, key);
        if (!group) {
            p->keys[p->groups++] = value;
            group = (uint32_t)p->groups;
            if (!cetta_mam_row_insert(&groups, view, key, group, NULL)) {
                cetta_mam_row_release(&groups);
                p->allocation_failed = true;
                return false;
            }
        }
        p->owner[i] = group - 1u;
    }
    cetta_mam_row_release(&groups);
    return p->groups >= 2;
}

static System selected_system(const System *s, Partition *p, bool *mask) {
    System sub = *s;
    sub.seed = p->seed;
    sub.count = 0;
    for (size_t i = 0; i < s->count; ++i) {
        bool include = p->owner[i] == SIZE_MAX || p->chosen[p->owner[i]];
        if (include) p->seed[sub.count++] = s->seed[i];
        if (mask) mask[i] = include;
    }
    return sub;
}

static bool discover_complete(Order *o) {
    if (!discover_order(o)) return false;
    for (size_t i = 0; i < o->system->view.rules; ++i) if (!o->drivers[i].level) return false;
    return true;
}

static bool complete_order(const System *s, Order *o) {
    return !order_prepare(s, o) && discover_complete(o);
}

static void group_header(const System *s, const Partition *p, FILE *out) {
    fputs("],\"relations\":[", out);
    for (size_t i = 0; i < p->width; ++i) {
        fprintf(out, "%s[", i ? "," : "");
        print_term(out, s->terms, p->columns[i].head);
        fprintf(out, ",%u]", p->columns[i].width-1);
    }
    fputs("],\"keys\":[", out);
    for (size_t j = 0; j < p->groups; ++j) {
        if (j) fputc(',', out);
        print_term(out, s->terms, p->keys[j]);
    }
    fputs("],\"selected\":[", out);
}

static bool discover_keys(const System *s, Partition *p) {
    if (!operands(s, p) || !discover_columns(s, p) || !group_seed(s, p)) return false;
    size_t count = 0;
    bool *safe = calloc(p->groups, sizeof(*safe));
    if (!safe) return false;
    for (size_t j = 0; j < p->groups; ++j) {
        Order one = {0};
        p->chosen[j] = true;
        System sub = selected_system(s, p, NULL);
        if (order_prepare(&sub, &one)) {
            order_free(&one);
            free(safe);
            return false;
        }
        safe[j] = discover_complete(&one);
        count += safe[j];
        p->chosen[j] = false;
        order_free(&one);
    }
    memcpy(p->chosen, safe, p->groups * sizeof(*safe));
    free(safe);
    return count && count < p->groups;
}

static bool keyed_image(const System *s, FILE *out) {
    Partition p = {0};
    Order o = {0};
    bool ok = discover_keys(s, &p);
    if (!ok) goto done;
    System sub = selected_system(s, &p, NULL);
    ok = complete_order(&sub, &o);
    if (!ok) goto done;
    fputs(keyed_law, out);
    for (size_t j = 0; j < p.width; ++j)
        fprintf(out, "%s%u", j ? "," : "", p.columns[j].field-1);
    group_header(s, &p, out);
    bool comma = false;
    for (size_t i = 0; i < p.groups; ++i) if (p.chosen[i]) {
        fprintf(out, "%s%zu", comma ? "," : "", i);
        comma = true;
    }
    fputc(']', out);
    fputs(substore, out);
    key_facts(out, &o);
    print_order(out, &o);
    fputs("}}", out);
done:
    order_free(&o);
    partition_free(&p);
    return ok;
}

static bool read_partition(const System *s, OslfEvidence *source, Partition *p, Schedule *plan) {
    if (!operands(s, p)) return false;
    for (size_t i = 0; i < p->width; ++i) {
        size_t index;
        if ((i && !evidence_char(source, ',')) || !evidence_nat(source, &index) ||
            index >= p->columns[i].width-1) return false;
        p->columns[i].field = (uint32_t)index + 1;
    }
    if (!group_seed(s, p)) return false;
    char *text = NULL;
    size_t length = 0;
    FILE *out = open_memstream(&text, &length);
    if (!out) return false;
    group_header(s, p, out);
    bool ok = !fclose(out) && evidence_prefix(source, text, length);
    free(text);
    if (!ok) return false;
    size_t last = 0;
    while (!evidence_char(source, ']')) {
        size_t group;
        if ((plan->chosen_keys && !evidence_char(source, ',')) || !evidence_nat(source, &group) ||
            group >= p->groups || (plan->chosen_keys && group <= last)) return false;
        last = group;
        ++plan->chosen_keys;
        p->chosen[group] = true;
    }
    plan->total_keys = p->groups;
    return plan->chosen_keys && plan->chosen_keys < p->groups &&
           evidence_prefix(source, substore, sizeof(substore)-1);
}

static void select_columns(Partition *p, Schedule *plan) {
    plan->columns = p->columns;
    plan->width = p->width;
    p->columns = NULL;
}

/* Trust neither the producer's seed assignment nor its claims about
 * overlaps. Reconstruct the entire cut from fields and key indices. */
static bool replay_keys(const System *s, const Partition *choices, const Driver *drivers,
                        Schedule *plan) {
    Partition p = {0};
    bool ok = operands(s, &p) && p.width == choices->width;
    for (size_t i = 0; ok && i < p.width; ++i) p.columns[i].field = choices->columns[i].field;
    ok = ok && group_seed(s, &p) && p.groups == choices->groups;
    if (ok) {
        plan->total_keys = p.groups;
        for (size_t i = 0; i < p.groups; ++i) {
            p.chosen[i] = choices->chosen[i];
            plan->chosen_keys += p.chosen[i];
        }
        plan->initial = calloc(s->count, sizeof(*plan->initial));
        System sub = selected_system(s, &p, plan->initial);
        ok = plan->initial && plan->chosen_keys && plan->chosen_keys < p.groups &&
             replay_drivers(&sub, drivers, plan) && plan->selected == s->view.rules;
        if (ok) select_columns(&p, plan);
    }
    partition_free(&p);
    return ok;
}

static bool automatic_keys(const System *s, Schedule *plan) {
    Partition p = {0};
    Order o = {0};
    bool ok = discover_keys(s, &p);
    if (ok) {
        System sub = selected_system(s, &p, NULL);
        ok = complete_order(&sub, &o) && replay_keys(s, &p, o.drivers, plan);
    }
    order_free(&o);
    partition_free(&p);
    return ok;
}

static bool read_keyed(const System *s, OslfEvidence *source, Schedule *plan) {
    Partition p = {0};
    Order o = {0};
    bool ok = read_partition(s, source, &p, plan);
    if (ok) {
        plan->initial = calloc(s->count, sizeof(*plan->initial));
        System sub = selected_system(s, &p, plan->initial);
        ok = plan->initial && !order_prepare(&sub, &o) && match_keys(source, &o) &&
             read_order(&o, source, plan) && plan->selected == s->view.rules &&
             evidence_char(source, '}') && evidence_char(source, '}');
        if (ok) select_columns(&p, plan);
    }
    order_free(&o);
    partition_free(&p);
    return ok;
}
