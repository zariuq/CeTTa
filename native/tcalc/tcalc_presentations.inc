/* Listed presentations are directed choices at an internal boundary.
 * Lookup never closes the list under equality or appends the original
 * to a matching case. The indices in the proof refer to this reading. */
typedef struct {
    TcTerm *values;
    size_t first, index, end;
} Presentation;

static TcStoreStatus lookup_presentations(TcTerms *terms, const PartCursor *read, TcTerm sort, TcTerm value,
                                            TcOpenScope scope, uint32_t port, Presentation *out,
                                            uint64_t *remaining) {
    TcTerm listing = read->store->how->presentations;
    if (!listing || !tc_form_head(terms, listing, "presentations")) return TC_STORE_INTERRUPTED;
    bool matched = false;
    size_t capacity = 0;
    for (uint32_t i = 2; i < tc_length(terms, listing); ++i) {
        if (!*remaining) return TC_STORE_INTERRUPTED;
        --*remaining;
        TcTerm fields = tc_item(terms, listing, i);
        if (tc_form_head(terms, fields, "scope")) {
            TcDecision status = tc_open_premise_proof(terms, fields, scope, &fields);
            if (status == TC_DECIDED_DECLINED) continue;
            if (status != TC_DECIDED_ADMITTED)
                return status == TC_DECIDED_NO_MEMORY ? TC_STORE_NO_MEMORY : TC_STORE_INTERRUPTED;
        }
        if (!tc_form_head(terms, fields, "show") || tc_length(terms, fields) < 3) return TC_STORE_INTERRUPTED;
        if (tc_item(terms, fields, 2) != value || !tc_same_sort(terms, tc_item(terms, fields, 1), sort)) continue;
        matched = true;
        for (uint32_t j = 3; j < tc_length(terms, fields); ++j) {
            if (!*remaining) return TC_STORE_INTERRUPTED;
            --*remaining;
            if (out->end == capacity) {
                if (capacity > SIZE_MAX / 2 / sizeof(TcTerm)) return TC_STORE_NO_MEMORY;
                capacity = capacity ? 2 * capacity : 4;
                TcTerm *values = realloc(out->values, capacity * sizeof(TcTerm));
                if (!values) return TC_STORE_NO_MEMORY;
                out->values = values;
            }
            out->values[out->end++] = tc_item(terms, fields, j);
        }
    }
    if (!matched && tc_item(terms, listing, 1) == tc_symbol(terms, "same", 4)) {
        out->values = malloc(sizeof(TcTerm));
        if (!out->values) return TC_STORE_NO_MEMORY;
        out->values[0] = value;
        out->end = 1;
    }
    if (read->positions) {
        TcTerm pos = tc_item(terms, read->positions, port + 1);
        if (tc_kind(terms, pos) != TC_INTEGER || tc_value(terms, pos) < 0 ||
            (uint64_t)tc_value(terms, pos) >= out->end) return TC_STORE_END;
        out->first = out->index = (size_t)tc_value(terms, pos);
        out->end = out->index + 1;
    }
    return TC_STORE_READY;
}

static TcTerm listed_citation(TcTerms *terms, const PartStore *store, TcTerm proof,
                               const Presentation *fields, uint32_t count) {
    if (!proof || count == UINT32_MAX) return 0;
    if (store->read && store->read->citation && proof < store->read->count && store->read->citation[proof])
        proof = store->read->citation[proof];
    TcTerm local[8];
    TcTerm *indices = count < 8 ? local : calloc((size_t)count + 1, sizeof(*indices));
    if (!indices) return 0;
    indices[0] = tc_symbol(terms, "positions", 9);
    bool ok = indices[0] != 0;
    for (uint32_t i = 0; ok && i < count; ++i) {
        if (fields[i].index > INT64_MAX) { ok = false; break; }
        indices[i + 1] = tc_integer(terms, (int64_t)fields[i].index);
        ok = indices[i + 1] != 0;
    }
    TcTerm positions = ok ? tc_expression(terms, indices, count + 1) : 0;
    if (indices != local) free(indices);
    TcTerm shown[] = {tc_symbol(terms, "listed", 6), positions, proof};
    return shown[0] && positions ? tc_expression(terms, shown, 3) : 0;
}

/* Return the Cartesian product in field order. The empty tuple has
 * exactly one presentation. A single empty field has none. */
static TcStoreStatus offer_answer(TcTerms *terms, PartCursor *read, TcTerm goal,
                                   TcPremiseAnswer answer, uint32_t output,
                                   PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
    if (!tc_form_head(terms, goal, "relation"))
        return offer_concrete(terms, read, goal, answer, output, scope, remaining);
    if (!answer.statement) return TC_STORE_NO_MEMORY;
    uint32_t width = tc_length(terms, answer.statement);
    if (width < 3 || width != tc_length(terms, goal)) return TC_STORE_END;
    /* A fact can have been issued with another spelling of the same
     * column sorts. Give the matcher the caller's signature while
     * preserving the provider, tuple, occurrences and evidence. */
    TcTerm sorts = tc_item(terms, answer.statement, 2), requested = tc_item(terms, goal, 2);
    if (sorts != requested && tc_same_signature(terms, sorts, requested)) {
        ContextFrame place = {.parent = answer.statement, .item = 2};
        answer.statement = fill(terms, &place, requested);
        if (!answer.statement) return TC_STORE_NO_MEMORY;
        sorts = requested;
    }
    if (store->how->internal != TC_INTERNAL_PRESENTED)
        return offer_concrete(terms, read, goal, answer, output, scope, remaining);
    if (tc_length(terms, sorts) != width - 2) return TC_STORE_END;
    Presentation *fields = calloc(width, sizeof(*fields));
    TcTerm *shown = calloc(width, sizeof(*shown));
    TcStoreStatus status = TC_STORE_NO_MEMORY;
    if (!fields || !shown) goto done;
    for (uint32_t i = 0; i < 3; ++i) shown[i] = tc_item(terms, answer.statement, i);
    status = TC_STORE_READY;
    for (uint32_t i = 3; i < width; ++i) {
        status = lookup_presentations(terms, read, tc_sort_form(terms, tc_item(terms, sorts, i - 2)),
                                      tc_item(terms, answer.statement, i), scope.open, i - 3, &fields[i], remaining);
        if (status != TC_STORE_READY || !fields[i].end) goto done;
    }
    for (;;) {
        if (!*remaining) { status = TC_STORE_INTERRUPTED; break; }
        --*remaining;
        for (uint32_t i = 3; i < width; ++i) shown[i] = fields[i].values[fields[i].index];
        TcPremiseAnswer result = {.statement = tc_expression(terms, shown, width), .height = answer.height};
        if (store->witness) {
            result.proof = listed_citation(terms, store, answer.proof, fields + 3, width - 3);
            if (!result.proof) { status = TC_STORE_NO_MEMORY; break; }
        }
        status = offer_concrete(terms, read, goal, result, 0, scope, remaining);
        if (status != TC_STORE_READY) break;
        uint32_t i = width;
        while (i > 3) {
            Presentation *field = &fields[i - 1];
            if (++field->index < field->end) break;
            field->index = field->first;
            --i;
        }
        if (i == 3) break;
    }
done:
    if (fields) for (uint32_t i = 3; i < width; ++i) free(fields[i].values);
    free(fields);
    free(shown);
    return status;
}

/* A step premise presents its input, asks for a real rewrite there
 * and presents that rewrite's result. A proof or hypothesis supplies
 * one already-checked child in place of asking the table. */
static TcStoreStatus listed_steps(TcTerms *terms, PartCursor *read, TcTerm goal,
                                   TcTerm input, TcTerm sort, TcTerm target_sort,
                                   const TcPremiseAnswer *provided, PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
    Presentation choices[2] = {0};
    TcStoreStatus status = lookup_presentations(terms, read, sort, input, scope.open, 0, choices, remaining);
    if (status != TC_STORE_READY) goto done;
    for (; choices[0].index < choices[0].end; ++choices[0].index) {
        TcTerm redex = choices[0].values[choices[0].index];
        size_t request = 0, count = 1;
        if (provided) {
            if (tc_item(terms, provided->statement, 2) != redex) continue;
        } else {
            status = tc_premise_request(terms, store->table, sort, redex, scope.open,
                                        TC_STEP_EDGE, TC_INTERNAL_PRESENTED, &request, &count);
            if (status != TC_STORE_READY) break;
        }
        size_t j = provided ? 0 : tc_first_unread(read->known, tc_step_question(request));
        for (; j < count; ++j) {
            if (!*remaining) { status = TC_STORE_INTERRUPTED; goto done; }
            --*remaining;
            TcPremiseAnswer raw = provided ? *provided :
                tc_premise_answer(terms, store->table, request, j, scope.open, tc_spelling(terms, redex));
            if (!raw.statement) { status = TC_STORE_NO_MEMORY; goto done; }
            TcTerm from, to;
            if (!tc_decode_endpoint_sorts(terms, tc_item(terms, raw.statement, 1), &from, &to) ||
                from != sort)
                continue;
            if (tc_ground(terms, target_sort) && !tc_has_binding(terms, target_sort) &&
                to != target_sort) continue;
            status = lookup_presentations(terms, read, to, tc_item(terms, raw.statement, 3),
                                          scope.open, 1, &choices[1], remaining);
            if (status != TC_STORE_READY) goto done;
            for (; choices[1].index < choices[1].end; ++choices[1].index) {
                if (!*remaining) { status = TC_STORE_INTERRUPTED; goto done; }
                --*remaining;
                TcTerm parts[] = {tc_item(terms, goal, 0), tc_item(terms, raw.statement, 1), input,
                                  choices[1].values[choices[1].index]};
                TcPremiseAnswer result = {.statement = tc_expression(terms, parts, 4), .height = raw.height};
                if (store->witness) {
                    result.proof = listed_citation(terms, store, raw.proof, choices, 2);
                    if (!result.proof) { status = TC_STORE_NO_MEMORY; goto done; }
                }
                status = offer_transition(terms, read, goal, result, scope, remaining);
                if (status != TC_STORE_READY) goto done;
            }
            free(choices[1].values);
            choices[1] = (Presentation){0};
        }
    }
done:
    free(choices[0].values);
    free(choices[1].values);
    return status;
}
