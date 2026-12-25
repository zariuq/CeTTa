#include "tcalc_formation.h"
#include "tcalc_derivation.h"

#include "tcalc_binder.h"
#include "tcalc_collection.h"
#include "tcalc_term_memo.h"

#include <stdlib.h>
#include <string.h>

typedef struct {
    TcTerm *value;
    size_t count, capacity, preferred;
    TcTermMemo seen;
} Preimages;

typedef struct {
    TcTerm sort, source, closed_source, closed_sort, sorts, suggestion;
    TcTerm wanted, closed_wanted; /* what the step has to make, or zero */
    Preimages *preimages;
    uint32_t spelling; /* formal display names, independent of the closed call key */
    TcSortEntry *opened;
    size_t openings;
    TcPremiseAnswer *answer;
    TcReachability *reach;
    size_t answers, capacity;
    uint64_t answer_revision;
    TcPremiseRelation relation;
    TcInternalPolicy internal;
    TcPlaces places;
    size_t input_prefix;
    bool visited, settled, pending, generating;
} Demand;

struct TcPremiseTable {
    Demand *demand;
    size_t count, capacity, next, boundary;
    uint64_t answer_revision;
    bool with_premises[TC_EDGE_RELATIONS];
    bool unresolved, has_paths, paired_equations, asks_results;
    TcTermSupply *supply;
    size_t current;  /* requests can reallocate the demand array */
    bool *incoming; /* permitted orientations for this one equation request */
    bool seeking, collecting;
    TcTerm suggestion, wanted;
    size_t input_prefix;
    bool generating;
    TcTermMemo attempted; /* next inhabitant rank per closed telescope and domain */
};

static void *grow(void *items, size_t *capacity, size_t item_size) {
    if (*capacity > SIZE_MAX / 2 / item_size) return NULL;
    size_t next = *capacity ? 2 * *capacity : 8;
    void *result = realloc(items, next * item_size);
    if (result) *capacity = next;
    return result;
}

bool tc_form_head(const TcTerms *terms, TcTerm form, const char *name) {
    if (tc_kind(terms, form) != TC_EXPRESSION || !tc_length(terms, form)) return false;
    TcTerm head = tc_item(terms, form, 0);
    if (tc_kind(terms, head) != TC_SYMBOL) return false;
    size_t length;
    const char *bytes = tc_bytes(terms, head, &length);
    return length == strlen(name) && !memcmp(bytes, name, length);
}

TcTerm tc_proof_assumption(const TcTerms *terms, const ProgramView *program, TcTerm citation) {
    if (!program->proof_assumptions || !tc_form_head(terms, citation, "hypothesis") ||
        tc_length(terms, citation) != 2) return 0;
    TcTerm index = tc_item(terms, citation, 1);
    if (tc_kind(terms, index) != TC_INTEGER) return 0;
    int64_t at = tc_value(terms, index);
    return at > 0 && (uint64_t)at < tc_length(terms, program->proof_assumptions) ?
        tc_item(terms, program->proof_assumptions, (uint32_t)at) : 0;
}

TcTerm tc_judgment_premise(const TcTerms *terms, const ProgramView *program, TcTerm citation) {
    const TcJudgmentPremises *calls = program->judgments;
    if (!calls || !calls->children || !tc_form_head(terms, citation, "judgment") ||
        tc_length(terms, citation) != 2) return 0;
    TcTerm index = tc_item(terms, citation, 1);
    if (tc_kind(terms, index) != TC_INTEGER) return 0;
    int64_t at = tc_value(terms, index);
    return at > 0 && (uint64_t)at <= calls->count ? calls->children[at - 1] : 0;
}

bool tc_transition_premise(const TcTerms *terms, TcTerm form, TcPremiseRelation *relation) {
    if (tc_length(terms, form) != 4) return false;
    TcPremiseRelation kind;
    if (tc_form_head(terms, form, "step")) kind = TC_STEP_EDGE;
    else if (tc_form_head(terms, form, "path")) kind = TC_REACHABILITY;
    else return false;
    if (relation) *relation = kind;
    return true;
}

static TcTerm symbol(TcTerms *terms, const char *name) {
    return tc_symbol(terms, name, strlen(name));
}

TcTerm tc_encode_endpoint_sorts(TcTerms *terms, TcTerm source, TcTerm target) {
    if (source == target) return source;
    TcTerm fields[] = {symbol(terms, "sorts"), source, target};
    return tc_expression(terms, fields, 3);
}

bool tc_decode_endpoint_sorts(TcTerms *terms, TcTerm form, TcTerm *source, TcTerm *target) {
    if (!form) return false;
    if (!tc_form_head(terms, form, "sorts")) {
        *source = *target = tc_sort_form(terms, form);
        return *source != 0;
    }
    if (tc_length(terms, form) != 3) return false;
    TcTerm written = tc_item(terms, form, 2);
    *source = tc_sort_form(terms, tc_item(terms, form, 1));
    *target = tc_sort_form(terms, written);
    return *source && *target;
}

/* The sorts of a step in the one form of its annotation, a single sort when
 * both are the same. What is no annotation of a step stays as written. */
TcTerm tc_endpoint_form(TcTerms *terms, TcTerm annotation) {
    TcTerm source, target;
    if (tc_decode_endpoint_sorts(terms, annotation, &source, &target))
        return tc_encode_endpoint_sorts(terms, source, target);
    return terms->failed ? 0 : annotation;
}

/* The same sorts as the annotation of a caller can match them. It can be
 * a pair of patterns with equal instances. Declined when it has a single
 * place for two sorts. */
TcDecision tc_endpoint_view(TcTerms *terms, TcTerm annotation, TcTerm pattern, TcNullaryValue value, TcTerm *view) {
    TcTerm source, target;
    if (!tc_decode_endpoint_sorts(terms, annotation, &source, &target))
        return terms->failed ? TC_DECIDED_NO_MEMORY : TC_DECIDED_DECLINED;
    if (!tc_form_head(terms, pattern, "sorts")) {
        if (source != target) return TC_DECIDED_DECLINED;
        *view = tc_sort_view(terms, source, pattern, value);
    } else {
        if (tc_length(terms, pattern) != 3) return TC_DECIDED_DECLINED;
        TcTerm fields[] = {tc_item(terms, pattern, 0),
                           tc_sort_view(terms, source, tc_item(terms, pattern, 1), value),
                           tc_sort_view(terms, target, tc_item(terms, pattern, 2), value)};
        *view = fields[1] && fields[2] ? tc_expression(terms, fields, 3) : 0;
    }
    return *view ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

/* A sort, or a list (sorts SORT ...) with every member in form. */
TcTerm tc_sort_annotation(TcTerms *terms, TcTerm form) {
    if (!form || !tc_form_head(terms, form, "sorts")) return tc_sort_form(terms, form);
    uint32_t width = tc_length(terms, form);
    TcTerm small[8], *fields = width <= 8 ? small : calloc(width, sizeof(*fields));
    if (!fields) { terms->failed = true; return 0; }
    fields[0] = tc_item(terms, form, 0);
    bool ok = true;
    for (uint32_t i = 1; ok && i < width; ++i)
        ok = (fields[i] = tc_sort_form(terms, tc_item(terms, form, i))) != 0;
    TcTerm result = ok ? tc_expression(terms, fields, width) : 0;
    if (fields != small) free(fields);
    return result;
}

/* A guard or an endpoint (HEAD SORT ...) with its sort in form. */
TcTerm tc_annotated_form(TcTerms *terms, TcTerm form) {
    uint32_t width = tc_length(terms, form);
    if (width < 2) return form;
    TcTerm small[8], *fields = width <= 8 ? small : calloc(width, sizeof(*fields));
    if (!fields) { terms->failed = true; return 0; }
    for (uint32_t i = 0; i < width; ++i) fields[i] = tc_item(terms, form, i);
    fields[1] = tc_sort_annotation(terms, fields[1]);
    TcTerm result = fields[1] ? tc_expression(terms, fields, width) : 0;
    if (fields != small) free(fields);
    return result;
}

/* Fresh names follow opening order, so canonical collections under a binder
 * keep their order when the same telescope is opened in another run. */
TcTerm tc_private_name(TcTerms *terms) {
    for (uint64_t nonce = terms->nodes; nonce < UINT64_MAX; ++nonce) {
        char bytes[9] = {0};
        for (size_t i = 1; i < sizeof(bytes); ++i) bytes[i] = (char)(nonce >> (8 * (sizeof(bytes) - 1 - i)));
        size_t live = terms->live;
        TcTerm name = tc_symbol(terms, bytes, sizeof(bytes));
        if (!name || terms->live > live) return name;
    }
    return 0;
}

bool tc_is_private_name(const TcTerms *terms, TcTerm name) {
    if (tc_kind(terms, name) != TC_SYMBOL) return false;
    size_t length;
    const char *bytes = tc_bytes(terms, name, &length);
    return length == 1 + sizeof(uint64_t) && !bytes[0];
}

static bool uses_scope_name(const TcTerms *terms, TcTerm term, TcOpenScope scope) {
    for (size_t i = 0; i < scope.count; ++i)
        if (scope.name[i].name == term) return true;
    for (uint32_t i = 0; i < tc_length(terms, term); ++i)
        if (uses_scope_name(terms, tc_item(terms, term, i), scope)) return true;
    return false;
}

TcTerm tc_close_telescope(TcTerms *terms, TcOpenScope scope, TcTerm tail) {
    for (size_t i = scope.count; tail && i > 0; --i) {
        TcSortEntry field = scope.name[i - 1];
        TcTerm body = tc_binder_capture(terms, &field.name, 1, tail);
        TcTerm fields[] = {symbol(terms, "Pi"), field.sort, body};
        tail = body ? tc_expression(terms, fields, 3) : 0;
    }
    return tail;
}

static TcTerm scope_sorts(TcTerms *terms, TcOpenScope scope) {
    if (scope.count >= UINT32_MAX || scope.count >= SIZE_MAX / sizeof(TcTerm)) return 0;
    for (size_t i = 0; i < scope.count; ++i)
        if (uses_scope_name(terms, scope.name[i].sort, scope))
            return tc_close_telescope(terms, scope, tc_expression(terms, NULL, 0));
    TcTerm local[8];
    TcTerm *fields = scope.count < 8 ? local : malloc((scope.count + 1) * sizeof(*fields));
    if (!fields) return 0;
    fields[0] = symbol(terms, "sorts");
    for (size_t i = 0; i < scope.count; ++i) fields[i + 1] = scope.name[i].sort;
    TcTerm result = tc_expression(terms, fields, (uint32_t)scope.count + 1);
    if (fields != local) free(fields);
    return result;
}

static TcTerm close_scope(TcTerms *terms, TcTerm term, TcOpenScope scope) {
    if (!scope.count) return term;
    if (scope.count > UINT32_MAX || scope.count > SIZE_MAX / sizeof(TcTerm)) return 0;
    TcTerm small[8];
    TcTerm *names = scope.count <= 8 ? small : malloc(scope.count * sizeof *names);
    if (!names) return 0;
    for (size_t i = 0; i < scope.count; ++i) names[i] = scope.name[i].name;
    TcTerm closure = tc_binder_capture(terms, names, (uint32_t)scope.count, term);
    if (names != small) free(names);
    return closure;
}

static TcTerm scope_form(TcTerms *terms, TcTerm sorts, TcTerm closure) {
    TcTerm fields[] = {symbol(terms, "scope"), sorts, closure};
    return tc_expression(terms, fields, 3);
}

TcTerm tc_close_premise_scope(TcTerms *terms, TcTerm term, TcOpenScope scope) {
    if (!scope.count) return term;
    return scope_form(terms, scope_sorts(terms, scope), close_scope(terms, term, scope));
}

/* Close a scope with the annotation that opened it. */
TcTerm tc_close_opened_scope(TcTerms *terms, TcTerm term, TcTerm sorts, TcOpenScope scope) {
    return scope.count ? scope_form(terms, sorts, close_scope(terms, term, scope)) : term;
}

static TcDecision open_scope(TcTerms *terms, TcTerm term, TcOpenScope scope, TcTerm *opened) {
    if (!scope.count) { *opened = term; return TC_DECIDED_ADMITTED; }
    TcBinder *binder = tc_binder_new(terms);
    if (!binder) return TC_DECIDED_NO_MEMORY;
    TcDecision status = TC_DECIDED_ADMITTED;
    for (size_t i = 0; i < scope.count; ++i) {
        if (tc_binder_tag(terms, term) != TC_BINDER_LAMBDA || tc_length(terms, term) != 2) {
            status = TC_DECIDED_DECLINED;
            break;
        }
        term = tc_binder_substitute(binder, tc_item(terms, term, 1), scope.name[i].name);
        if (!term) { status = TC_DECIDED_NO_MEMORY; break; }
    }
    tc_binder_free(binder);
    if (status == TC_DECIDED_ADMITTED) *opened = term;
    return status;
}

static bool proof_sorts(const TcTerms *terms, TcTerm proof, TcTerm *sorts, size_t *count) {
    if (tc_length(terms, proof) != 3 || !tc_form_head(terms, proof, "scope")) return false;
    *sorts = tc_item(terms, proof, 1);
    if (tc_form_head(terms, *sorts, "sorts")) {
        *count = tc_length(terms, *sorts) - 1;
        return *count > 0;
    }
    TcTerm tail = *sorts, domain, body;
    *count = 0;
    while (tc_telescope_field(terms, tail, &domain, &body)) {
        ++*count;
        tail = tc_item(terms, body, 1);
    }
    return *count > 0 && tc_kind(terms, tail) == TC_EXPRESSION && !tc_length(terms, tail);
}

static TcDecision scope_domain(TcTerms *terms, TcBinder **binder, TcTerm *sorts, size_t at,
                               TcTerm name, TcTerm *domain) {
    if (tc_form_head(terms, *sorts, "sorts")) *domain = tc_item(terms, *sorts, (uint32_t)at + 1);
    else {
        uint64_t steps = TC_WRITTEN_STEPS;
        TcDecision status = tc_function_scope(terms, binder, *sorts, name, domain, sorts, &steps);
        if (status != TC_DECIDED_ADMITTED) return status;
    }
    *domain = tc_sort_form(terms, *domain);
    return *domain ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

TcDecision tc_open_premise_proof(TcTerms *terms, TcTerm proof, TcOpenScope scope, TcTerm *claim) {
    TcTerm sorts;
    if (!scope.count) {
        if (tc_form_head(terms, proof, "scope")) return TC_DECIDED_DECLINED;
        *claim = proof;
        return TC_DECIDED_ADMITTED;
    }
    size_t count;
    if (!proof_sorts(terms, proof, &sorts, &count) || count != scope.count)
        return TC_DECIDED_DECLINED;
    TcBinder *binder = NULL;
    TcDecision status = TC_DECIDED_ADMITTED;
    for (size_t i = 0; status == TC_DECIDED_ADMITTED && i < count; ++i) {
        TcTerm sort;
        status = scope_domain(terms, &binder, &sorts, i, scope.name[i].name, &sort);
        if (status == TC_DECIDED_ADMITTED &&
            scope.name[i].sort != sort) status = TC_DECIDED_DECLINED;
    }
    tc_binder_free(binder);
    return status == TC_DECIDED_ADMITTED ? open_scope(terms, tc_item(terms, proof, 2), scope, claim) : status;
}

TcDecision tc_fresh_proof_scope(TcTerms *terms, TcTerm proof, TcSortEntry **names, size_t *count) {
    *names = NULL;
    *count = 0;
    if (!tc_form_head(terms, proof, "scope")) return TC_DECIDED_ADMITTED;
    TcTerm sorts;
    size_t length;
    if (!proof_sorts(terms, proof, &sorts, &length)) return TC_DECIDED_DECLINED;
    TcSortEntry *entries = calloc(length, sizeof(*entries));
    if (!entries) return TC_DECIDED_NO_MEMORY;
    TcBinder *binder = NULL;
    TcDecision status = TC_DECIDED_ADMITTED;
    for (size_t i = 0; status == TC_DECIDED_ADMITTED && i < length; ++i) {
        TcTerm name = tc_private_name(terms);
        TcTerm sort;
        status = name ? scope_domain(terms, &binder, &sorts, i, name, &sort) : TC_DECIDED_NO_MEMORY;
        if (status == TC_DECIDED_ADMITTED && !tc_ground(terms, sort)) status = TC_DECIDED_DECLINED;
        if (status != TC_DECIDED_ADMITTED) break;
        entries[i] = (TcSortEntry){name, sort};
    }
    tc_binder_free(binder);
    if (status != TC_DECIDED_ADMITTED) { free(entries); return status; }
    *names = entries;
    *count = length;
    return TC_DECIDED_ADMITTED;
}

TcTerm tc_relation_table(TcTerms *terms, const ProgramView *program, TcTerm name, TcTerm sorts) {
    for (size_t i = 0; i < program->relations; ++i) {
        TcTerm table = program->relation[i];
        if (tc_item(terms, table, 1) == name && tc_same_signature(terms, tc_item(terms, table, 2), sorts)) return table;
    }
    return 0;
}

bool tc_relation_endpoint(const TcTerms *terms, TcTerm form, TcRelationEndpoint *endpoint) {
    uint32_t length = tc_length(terms, form);
    if (length < 3) return false;
    TcTerm sort = tc_item(terms, form, 1), head = tc_item(terms, form, 2);
    /* Scope is checked once, when validating the relation declaration. */
    if (!tc_ground(terms, sort)) return false;
    TcKind kind = tc_kind(terms, head);
    if (kind == TC_SYMBOL || kind == TC_STRING)
        *endpoint = (TcRelationEndpoint){.form = form, .sort = sort, .head = head, .first = 3, .count = length - 3};
    else if (kind == TC_INTEGER && length == 3)
        *endpoint = (TcRelationEndpoint){.form = form, .sort = sort, .first = 2, .count = 1};
    else return false;
    return true;
}

uint32_t tc_relation_position(const TcTerms *terms, TcRelationEndpoint endpoint, uint32_t field) {
    return (uint32_t)tc_value(terms, tc_item(terms, endpoint.form, endpoint.first + field));
}

static bool endpoint_ports(TcTerms *terms, const ProgramView *program, TcTerm sorts,
                            TcRelationEndpoint endpoint, bool *seen) {
    if (endpoint.head) {
        /* The endpoint names an operation even when the same spelling
         * also denotes a literal in the source language. */
        TcTerm node = tc_expression(terms, &endpoint.head, 1);
        uint64_t nothing = 0; /* without fields the sort is the declared one */
        if (!node || tc_formation_sort(terms, program, node, NULL, 0, &nothing) != endpoint.sort)
            return false;
        for (size_t i = 0; i < program->ports; ++i) {
            TcContextPort port = program->port[i];
            if (port.equational && port.head == endpoint.head && port.port != UINT32_MAX && port.port >= endpoint.count)
                return false;
        }
    }
    uint32_t arity = tc_length(terms, sorts) - 1;
    for (uint32_t i = 0; i < endpoint.count; ++i) {
        TcTerm selector = tc_item(terms, endpoint.form, endpoint.first + i);
        if (tc_kind(terms, selector) != TC_INTEGER) return false;
        int64_t index = tc_value(terms, selector);
        if (index < 0 || (uint64_t)index >= arity || seen[index]) return false;
        seen[index] = true;
        TcTerm sort = tc_item(terms, sorts, (uint32_t)index + 1);
        if (!endpoint.head) {
            if (sort != endpoint.sort) return false;
        } else {
            const TcContextPort *port = tc_port(program, endpoint.head, i, true);
            if (!port || port->sort != sort) return false;
        }
    }
    return true;
}

static TcDecision check_relation_step(TcTerms *terms, const ProgramView *program, TcTerm definition) {
    if (tc_length(terms, definition) != 5) return TC_DECIDED_DECLINED;
    TcTerm sorts = tc_item(terms, definition, 2);
    TcTerm from = tc_item(terms, definition, 3), to = tc_item(terms, definition, 4);
    TcRelationEndpoint input, output;
    if (!tc_form_head(terms, sorts, "sorts") || !tc_form_head(terms, from, "from") || !tc_form_head(terms, to, "to") ||
        !tc_relation_endpoint(terms, from, &input) || !tc_relation_endpoint(terms, to, &output)) return TC_DECIDED_DECLINED;
    TcDecision closed = tc_locally_closed(terms, input.sort);
    if (closed != TC_DECIDED_ADMITTED) return closed;
    closed = tc_locally_closed(terms, output.sort);
    if (closed != TC_DECIDED_ADMITTED) return closed;
    uint32_t arity = tc_length(terms, sorts) - 1;
    if (arity > UINT32_MAX - 3 || input.count > arity || output.count != arity - input.count) return TC_DECIDED_DECLINED;
    bool *seen = calloc(arity ? arity : 1, sizeof(*seen));
    if (!seen) return TC_DECIDED_NO_MEMORY;
    bool valid = endpoint_ports(terms, program, sorts, input, seen) && endpoint_ports(terms, program, sorts, output, seen);
    free(seen);
    return valid ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
}

TcDecision tc_check_relation_definition(TcTerms *terms, const ProgramView *program, TcTerm definition,
                                        uint64_t *remaining) {
    if (tc_length(terms, definition) < 3) return TC_DECIDED_DECLINED;
    TcTerm sorts = tc_item(terms, definition, 2);
    if (!tc_form_head(terms, sorts, "sorts")) return TC_DECIDED_DECLINED;
    /* A dependent function in the key can bind indices of its own.
     * The key is independent of the caller, including for an empty table. */
    TcDecision closed = tc_locally_closed(terms, sorts);
    if (closed != TC_DECIDED_ADMITTED) return closed;
    if (tc_form_head(terms, definition, "relation-step")) return check_relation_step(terms, program, definition);
    if (tc_form_head(terms, definition, "collection-members")) {
        if (tc_length(terms, definition) != 3 || tc_length(terms, sorts) != 3) return TC_DECIDED_DECLINED;
        TcTerm collection = tc_item(terms, sorts, 1);
        return tc_length(terms, collection) == 2 && tc_builtin_collection_kind(terms, collection) &&
            tc_item(terms, collection, 1) == tc_item(terms, sorts, 2) ?
            TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
    }
    if (!tc_form_head(terms, definition, "relation-table")) return TC_DECIDED_DECLINED;
    for (uint32_t i = 3; i < tc_length(terms, definition); ++i) {
        TcTerm tuple = tc_item(terms, definition, i);
        if (!tc_form_head(terms, tuple, "tuple") || tc_length(terms, tuple) != tc_length(terms, sorts))
            return TC_DECIDED_DECLINED;
        for (uint32_t j = 1; j < tc_length(terms, sorts); ++j) {
            TcDecision status = tc_formed_at(terms, program, tc_item(terms, tuple, j), tc_item(terms, sorts, j), remaining);
            if (status != TC_DECIDED_ADMITTED) return status;
        }
    }
    return TC_DECIDED_ADMITTED;
}

TcTerm tc_relation_statement(TcTerms *terms, TcTerm name, TcTerm sorts, TcTerm tuple) {
    uint32_t length = tc_length(terms, tuple);
    if (!length || length > UINT32_MAX - 2 || (uint64_t)length + 2 > SIZE_MAX / sizeof(TcTerm)) return 0;
    TcTerm local[8];
    TcTerm *fields = length <= 6 ? local : malloc(((size_t)length + 2) * sizeof(*fields));
    if (!fields) return 0;
    fields[0] = symbol(terms, "relation");
    fields[1] = name;
    fields[2] = sorts;
    for (uint32_t i = 1; i < length; ++i) fields[i + 2] = tc_item(terms, tuple, i);
    TcTerm result = tc_expression(terms, fields, length + 2);
    if (fields != local) free(fields);
    return result;
}

TcDecision tc_check_relation_fact(TcTerms *terms, const ProgramView *program, TcTerm fact, uint64_t *remaining) {
    if (!tc_form_head(terms, fact, "fact") || tc_length(terms, fact) != 4) return TC_DECIDED_DECLINED;
    TcTerm sorts = tc_item(terms, fact, 2), tuple = tc_item(terms, fact, 3);
    if (!tc_form_head(terms, sorts, "sorts") || !tc_form_head(terms, tuple, "tuple") ||
        tc_length(terms, sorts) != tc_length(terms, tuple)) return TC_DECIDED_DECLINED;
    TcTerm table = tc_relation_table(terms, program, tc_item(terms, fact, 1), sorts);
    if (!tc_form_head(terms, table, "relation-table")) return TC_DECIDED_DECLINED;
    for (uint32_t i = 3; i < tc_length(terms, table); ++i) {
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        --*remaining;
        if (tc_item(terms, table, i) == tuple) return TC_DECIDED_ADMITTED;
    }
    return TC_DECIDED_DECLINED;
}

TcTerm tc_witness_edge(TcTerms *terms, const ProgramView *program,
                        TcContextMove move, const TcContextSelector *place) {
    size_t tail = 1u + (move.representative != 0) + (move.cut != 0) + (move.choices != 0);
    if (move.depth > UINT32_MAX - tail || move.depth > SIZE_MAX / sizeof(TcTerm) - tail) return 0;
    size_t length = move.depth + tail;
    TcTerm small[8];
    TcTerm *ports = length <= 8 ? small : malloc(length * sizeof(*ports));
    if (!ports) return 0;
    ports[0] = symbol(terms, "at");
    size_t next = 1;
    if (move.representative) {
        TcTerm source[] = {symbol(terms, "in"), move.representative};
        ports[next++] = tc_expression(terms, source, 2);
    }
    for (size_t i = 0; i < move.depth; ++i) {
        TcTerm port = tc_integer(terms, place[i].port);
        if (place[i].keep) {
            TcTerm selector[] = {symbol(terms, "keep"), port};
            port = tc_expression(terms, selector, 2);
        }
        ports[next++] = port;
    }
    if (move.cut) ports[next++] = move.cut;
    if (move.choices) ports[length - 1] = move.choices;
    TcTerm address = tc_expression(terms, ports, (uint32_t)length);
    if (ports != small) free(ports);
    TcStoredRule rule = program->rule[move.rule];
    const char *direction = rule.direction == TC_FORWARD ? "forward" :
                            rule.direction == TC_REVERSE ? "reverse" : "rewrite";
    const char *label = program->name + rule.name;
    TcTerm fields[] = {symbol(terms, direction), tc_string(terms, label, strlen(label)),
                       address, move.written ? move.written : move.value, move.premises};
    TcTerm edge = tc_expression(terms, fields, move.premises ? 5 : 4);
    if (!edge || !move.symmetric) return edge;
    TcTerm inverse[] = {symbol(terms, "symmetry"), move.value, edge};
    return tc_expression(terms, inverse, 3);
}

TcStoreStatus tc_premise_request(TcTerms *terms, TcPremiseTable *table, TcTerm sort, TcTerm source,
                                   TcOpenScope scope, TcPremiseRelation relation, TcInternalPolicy internal,
                                   size_t *request, size_t *answers) {
    return tc_request_at(terms, table, sort, source, 0, scope, relation, internal, TC_DECLARED_PLACES,
                         tc_spelling(terms, source), request, answers);
}

TcStoreStatus tc_request_at(TcTerms *terms, TcPremiseTable *table, TcTerm sort, TcTerm source, TcTerm wanted,
                            TcOpenScope scope, TcPremiseRelation relation, TcInternalPolicy internal,
                            TcPlaces places, uint32_t spelling, size_t *request, size_t *answers) {
    /* A request only sees answers already proved. A cycle without a
     * first answer therefore contributes no evidence to the table. */
    internal = tc_premise_policy(internal, relation == TC_EQUATION_EDGE || relation == TC_EQUIVALENCE);
    TcTerm sorts = scope.count ? scope_sorts(terms, scope) : 0;
    if (scope.count && !sorts) return TC_STORE_NO_MEMORY;
    sort = tc_sort_form(terms, sort);
    TcTerm closed = close_scope(terms, source, scope);
    TcTerm closed_sort = sort ? close_scope(terms, sort, scope) : 0;
    if (!table->asks_results || relation != TC_STEP_EDGE) wanted = 0;
    TcTerm closed_wanted = wanted ? close_scope(terms, wanted, scope) : 0;
    if (!closed || !closed_sort || (wanted && !closed_wanted)) return TC_STORE_NO_MEMORY;
    for (size_t i = 0; i < table->count; ++i) {
        Demand *entry = &table->demand[i];
        if (entry->closed_source != closed || entry->closed_sort != closed_sort || entry->sorts != sorts ||
            entry->closed_wanted != closed_wanted ||
            entry->relation != relation || entry->internal != internal || entry->places != places) continue;
        *request = i;
        *answers = entry->answers;
        return TC_STORE_READY;
    }
    if (table->count == table->capacity) {
        Demand *entries = grow(table->demand, &table->capacity, sizeof(*entries));
        if (!entries) return TC_STORE_NO_MEMORY;
        table->demand = entries;
    }
    TcSortEntry *opened = NULL;
    if (scope.count) {
        if (scope.count > SIZE_MAX / sizeof(*opened)) return TC_STORE_NO_MEMORY;
        opened = malloc(scope.count * sizeof(*opened));
        if (!opened) return TC_STORE_NO_MEMORY;
        memcpy(opened, scope.name, scope.count * sizeof(*opened));
    }
    *request = table->count++;
    *answers = 0;
    if (relation >= TC_EDGE_RELATIONS) table->has_paths = true;
    table->demand[*request] = (Demand){.sort = sort, .source = source, .closed_source = closed, .closed_sort = closed_sort,
                                     .wanted = wanted, .closed_wanted = closed_wanted,
                                     .sorts = sorts, .opened = opened, .openings = scope.count,
                                     .relation = relation, .internal = internal, .places = places,
                                     .spelling = tc_spelling_parameters(terms, source, spelling)};
    return TC_STORE_READY;
}

TcPremiseAnswer tc_premise_answer(TcTerms *terms, const TcPremiseTable *table, size_t request, size_t index,
                                  TcOpenScope scope, uint32_t spelling) {
    const Demand *demand = &table->demand[request];
    TcPremiseAnswer answer = demand->reach ?
        tc_reachability_answer(terms, demand->reach, index, (TcOpenScope){demand->opened, demand->openings}) :
        demand->answer[index];
    if (demand->reach)
        answer.statement = close_scope(terms, answer.statement, (TcOpenScope){demand->opened, demand->openings});
    if (!answer.statement) return (TcPremiseAnswer){0};
    if (open_scope(terms, answer.statement, scope, &answer.statement) != TC_DECIDED_ADMITTED)
        return (TcPremiseAnswer){0};
    answer.output = tc_item(terms, answer.statement, 3);
    TcTerm source_sort;
    if (!tc_decode_endpoint_sorts(terms, tc_item(terms, answer.statement, 1), &source_sort, &answer.sort))
        return (TcPremiseAnswer){0};
    answer.spelling = tc_spelling_instance(terms, demand->spelling, spelling, answer.spelling);
    return answer;
}

/* The endpoint is a search suggestion. Reopen it in the demand's
 * own scope when another caller already installed this question. */
TcDecision tc_suggest_endpoint(TcTerms *terms, TcPremiseTable *table, size_t i,
                              TcOpenScope scope, TcTerm value) {
    Demand *demand = &table->demand[i];
    if (demand->suggestion || !value) return TC_DECIDED_ADMITTED;
    TcTerm closed = close_scope(terms, value, scope);
    if (!closed) return TC_DECIDED_NO_MEMORY;
    return open_scope(terms, closed, (TcOpenScope){demand->opened, demand->openings}, &demand->suggestion);
}

TcTerm tc_suggested_endpoint(const TcPremiseTable *table) { return table->suggestion; }
TcTerm tc_wanted_result(const TcPremiseTable *table) { return table->wanted; }
bool tc_asks_results(const TcPremiseTable *table) { return table->asks_results; }

/* Enumerate the domain in the caller's scope. A declared but unused
 * parameter needs one witness. A missing witness in a finite prefix
 * leaves the demand open, including at a sort with no nullary head. */
TcDecision tc_inhabitant(TcTerms *terms, const ProgramView *program, TcPremiseTable *table,
                         TcOpenScope scope, TcTerm sort, TcTerm *value, uint64_t *remaining) {
    sort = tc_sort_form(terms, sort);
    if (!sort) return TC_DECIDED_NO_MEMORY;
    for (size_t i = 0; i < scope.count; ++i) {
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        --*remaining;
        if (scope.name[i].sort == sort) {
            *value = scope.name[i].name;
            return TC_DECIDED_ADMITTED;
        }
    }
    if (!table) return TC_DECIDED_INTERRUPTED;
    /* A later round reopens fresh names. Remember the rank in the
     * closed telescope, never the temporary names used to check it. */
    TcTerm key = tc_close_premise_scope(terms, sort, scope);
    if (!key) return TC_DECIDED_NO_MEMORY;
    const size_t start = tc_memo_get(&table->attempted, key);
    for (size_t i = start; i < table->input_prefix; ++i) {
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        --*remaining;
        TcTerm candidate;
        TcDecision status = tc_term_in_scope(terms, program, &table->supply, i, sort,
                                              false, false, scope, &candidate, remaining);
        if (status == TC_DECIDED_DECLINED) continue;
        if (status != TC_DECIDED_ADMITTED) return status;
        status = tc_inhabitant_formed(terms, program, candidate, sort, scope, remaining);
        if (status == TC_DECIDED_ADMITTED) {
            if (i <= UINT32_MAX) tc_memo_put(&table->attempted, key, (TcTerm)i);
            *value = candidate;
            return status;
        }
        if (status != TC_DECIDED_DECLINED &&
            !(status == TC_DECIDED_INTERRUPTED && *remaining)) return status;
    }
    if (start < table->input_prefix && table->input_prefix <= UINT32_MAX)
        tc_memo_put(&table->attempted, key, (TcTerm)table->input_prefix);
    table->generating = table->unresolved = true;
    return TC_DECIDED_DECLINED;
}

void tc_premise_unresolved(TcPremiseTable *table) {
    table->unresolved = true;
}

/* Ask the same fair enumeration used for open premise inputs for
 * another round when a context can have arbitrarily many layers. */
bool tc_premise_expand(TcPremiseTable *table, size_t needed) {
    if (!table) return false;
    if (needed <= table->input_prefix) return true;
    table->generating = table->unresolved = true;
    return false;
}

/* An open family requests another finite prefix. It stays runnable even
 * when no answer has been added since the last round. The proposal pass
 * at prefix zero is always tried before any generated assignment. */
TcStoreStatus tc_premise_values(TcTerms *terms, const ProgramView *program, TcPremiseTable *table,
                                TcOpenScope scope, TcTerm goal, TcTerm later,
                                TcTerm **values, size_t *count, uint64_t *remaining) {
    table->unresolved = true;
    table->generating = true;
    *count = table->input_prefix;
    TcDecision status = tc_term_prefix(terms, program, &table->supply, scope, goal, later,
                                       *count, values, remaining);
    if (status == TC_DECIDED_ADMITTED) return TC_STORE_READY;
    return status == TC_DECIDED_NO_MEMORY ? TC_STORE_NO_MEMORY : TC_STORE_INTERRUPTED;
}

static bool answered(const Demand *demand, TcTerm value, TcTerm sort) {
    for (size_t i = 0; i < demand->answers; ++i)
        if (demand->answer[i].output == value && demand->answer[i].sort == sort) return true;
    return false;
}

static bool remember(TcTerms *terms, const ProgramView *program, Demand *demand,
                      TcContextMove move, const TcContextSelector *place, bool witness) {
    if (demand->answers == demand->capacity) {
        TcPremiseAnswer *replies = grow(demand->answer, &demand->capacity, sizeof(*replies));
        if (!replies) return false;
        demand->answer = replies;
    }
    TcTerm head = symbol(terms, demand->places == TC_COMPATIBLE_PLACES ? "compatible" :
                        demand->relation == TC_STEP_EDGE ? "step" : "equation-step");
    TcTerm sorts = tc_encode_endpoint_sorts(terms, demand->sort, move.sort);
    TcTerm fields[] = {head, sorts, demand->source, move.value, 0};
    TcOpenScope scope = {demand->opened, demand->openings};
    TcTerm statement = close_scope(terms, tc_expression(terms, fields, 4), scope);
    if (!statement) return false;
    if (witness) {
        TcTerm path[] = {symbol(terms, "witness"), tc_witness_edge(terms, program, move, place)};
        fields[4] = tc_expression(terms, path, 2);
        if (!fields[4]) return false;
    }
    TcTerm proof = 0;
    if (witness) {
        proof = close_scope(terms, tc_expression(terms, fields, 5), scope);
        if (!proof) return false;
        if (scope.count) {
            proof = scope_form(terms, demand->sorts, proof);
            if (!proof) return false;
        }
    }
    if (program->proof_alternatives && proof)
        for (size_t i = 0; i < demand->answers; ++i)
            if (demand->answer[i].proof == proof) return true;
    if (move.premise_height == UINT32_MAX) return false;
    demand->answer[demand->answers++] =
        (TcPremiseAnswer){statement, proof, move.value, move.sort, move.premise_height + 1, move.spelling};
    return true;
}

static bool opposite_equation(const ProgramView *program, TcStoredRule first, TcStoredRule second) {
    if (!second.contextual || second.direction == TC_REWRITE || second.direction == first.direction ||
        second.takes != 1 || second.makes != 1 || second.tells || second.check_count ||
        second.reads != first.reads || second.sort != first.sort ||
        second.target_sort != first.target_sort || second.locals != first.locals) return false;
    const TcTerm *a = program->term + first.terms, *b = program->term + second.terms;
    return a[0] == b[1 + second.reads] && b[0] == a[1 + second.reads] &&
        !memcmp(a + 1, b + 1, second.reads * sizeof(*a)) &&
        !strcmp(program->name + first.name, program->name + second.name);
}

/* The syntax reader installs adjacent orientations. Programmatic
 * declarations may supply just one direction. For them, keep searching
 * both frontiers until the whole table settles. */
static bool paired_equation(const ProgramView *program, size_t i) {
    TcStoredRule rule = program->rule[i];
    if (!rule.contextual || rule.reads || rule.takes != 1 || rule.makes != 1 ||
        rule.tells || rule.check_count || rule.sort != rule.target_sort) return false;
    if (rule.direction == TC_FORWARD)
        return i + 1 < program->rules && opposite_equation(program, rule, program->rule[i + 1]);
    return i > 0 && opposite_equation(program, rule, program->rule[i - 1]);
}

bool tc_occurs(const TcTerms *terms, TcTerm part, TcTerm term) {
    if (part == term) return true;
    for (uint32_t i = 0; i < tc_length(terms, term); ++i)
        if (tc_occurs(terms, part, tc_item(terms, term, i))) return true;
    return false;
}

/* A premise asks for a value, and the rule makes a term with it. */
static bool asks_result(const TcTerms *terms, const ProgramView *program, TcStoredRule rule) {
    if (!rule.contextual || rule.direction != TC_REWRITE || rule.takes != 1 || rule.makes != 1 ||
        rule.tells || rule.check_count) return false;
    const TcTerm *term = program->term + rule.terms;
    for (uint32_t i = 1; i <= rule.reads; ++i)
        if (tc_form_head(terms, term[i], "inhabited") && tc_length(terms, term[i]) == 3 &&
            tc_kind(terms, tc_item(terms, term[i], 2)) == TC_LOCAL &&
            tc_occurs(terms, tc_item(terms, term[i], 2), term[1 + rule.reads])) return true;
    return false;
}

TcPremiseTable *tc_premise_table_new(const TcTerms *terms, const ProgramView *program) {
    TcPremiseTable *table = calloc(1, sizeof(*table));
    if (!table) return NULL;
    table->paired_equations = program->equations;
    /* Between equal terms the step can start and end elsewhere. */
    for (size_t i = 0; !program->equations && !table->asks_results && i < program->rules; ++i)
        table->asks_results = asks_result(terms, program, program->rule[i]);
    for (size_t i = 0; i < program->rules; ++i) {
        TcStoredRule rule = program->rule[i];
        if (table->paired_equations && rule.direction != TC_REWRITE && !paired_equation(program, i))
            table->paired_equations = false;
        if (rule.contextual && rule.reads)
            table->with_premises[rule.direction == TC_REWRITE ? TC_STEP_EDGE : TC_EQUATION_EDGE] = true;
    }
    return table;
}

void tc_premise_table_free(TcPremiseTable *table) {
    if (!table) return;
    for (size_t i = 0; i < table->count; ++i) {
        free(table->demand[i].opened);
        free(table->demand[i].answer);
        Preimages *sources = table->demand[i].preimages;
        if (sources) {
            free(sources->seen.slots);
            free(sources->value);
            free(sources);
        }
        tc_reachability_free(table->demand[i].reach);
    }
    free(table->attempted.slots);
    tc_term_supply_free(table->supply);
    free(table->incoming);
    free(table->demand);
    free(table);
}

size_t tc_premise_answer_count(const TcPremiseTable *table, size_t request) {
    return table->demand[request].answers;
}

/* A stopped request may still be incomplete, for instance after a
 * rank cut or a suspended check of a dependent argument. */
bool tc_equation_exhausted(const TcPremiseTable *table, size_t request, size_t consumed) {
    if (!table->paired_equations || request >= table->count) return false;
    const Demand *d = &table->demand[request];
    return d->relation == TC_EQUATION_EDGE && d->visited && d->settled &&
        !d->pending && !d->generating && d->answers == consumed;
}

/* Revisit a request after growth of a relevant proof frontier. */
static bool ready(const TcPremiseTable *table, size_t i) {
    const Demand *demand = &table->demand[i];
    return !demand->settled && (!demand->visited || demand->generating ||
                                demand->answer_revision != table->answer_revision);
}

static TcDecision visit_reachability(TcTerms *terms, const ProgramView *program, TcPremiseTable *table,
                                      size_t i, bool witness, uint64_t *remaining) {
    Demand request = table->demand[i];
    TcOpenScope scope = {request.opened, request.openings};
    uint64_t revision = table->answer_revision;
    if (!request.reach) {
        TcDecision status = tc_formed_in(terms, program, request.source, request.sort, scope, remaining);
        if (status == TC_DECIDED_DECLINED || (status == TC_DECIDED_INTERRUPTED && *remaining)) {
            table->demand[i].settled = true;
            table->demand[i].pending = status == TC_DECIDED_INTERRUPTED;
            return TC_DECIDED_ADMITTED;
        }
        if (status != TC_DECIDED_ADMITTED) return status;
        request.reach = tc_reachability_new(request.sort, request.source, request.relation, request.spelling);
        if (!request.reach) return TC_DECIDED_NO_MEMORY;
        table->demand[i].reach = request.reach;
    }
    bool advanced = false, pending = false;
    TcDecision status = tc_reachability_advance(terms, program, table, request.reach, scope, request.internal, witness,
                                                &advanced, &pending, remaining);
    Demand *entry = &table->demand[i];
    entry->pending |= pending;
    entry->answers = tc_reachability_count(request.reach);
    if (advanced || entry->answers != request.answers) {
        if (table->answer_revision == UINT64_MAX) return TC_DECIDED_NO_MEMORY;
        ++table->answer_revision;
    }
    if (status == TC_DECIDED_ADMITTED) {
        entry->visited = true;
        entry->answer_revision = revision;
    }
    return status;
}

/* An unresolved match asks for the other orientation of that
 * declaration. Reversing unrelated equations would duplicate direct
 * proofs. A declaration name may have several typed instances. */
TcDecision tc_premise_inverse(TcPremiseTable *table, const ProgramView *program, TcStoredRule blocked) {
    if (!table || !table->collecting || blocked.takes != 1 || blocked.makes != 1 ||
        blocked.tells || blocked.check_count) return TC_DECIDED_DECLINED;
    bool seed = false;
    for (size_t j = 0; j < program->rules; ++j) {
        if (!opposite_equation(program, blocked, program->rule[j])) continue;
        if (!table->incoming) {
            table->incoming = calloc(program->rules, sizeof(*table->incoming));
            if (!table->incoming) return TC_DECIDED_NO_MEMORY;
        }
        table->incoming[j] = true;
        table->seeking = true;
        seed = !table->demand[table->current].visited;
    }
    return seed ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
}

/* A finite prefix belongs to the caller. In particular a candidate
 * can mention an enclosing name absent from a different request. */
bool tc_premise_offer(TcPremiseTable *table, TcTerm value, bool preferred) {
    if (!value) return false;
    Demand *entry = &table->demand[table->current];
    if (!entry->preimages) entry->preimages = calloc(1, sizeof(*entry->preimages));
    Preimages *p = entry->preimages;
    if (!p) return false;
    if (tc_memo_get(&p->seen, value)) return true;
    if (p->count == p->capacity) {
        TcTerm *more = grow(p->value, &p->capacity, sizeof(*more));
        if (!more) return false;
        p->value = more;
    }
    /* Keep a dense prefix of hints and goal-directed proposals.
     * The displaced source is still tried before enumeration. */
    size_t i = preferred ? p->preferred++ : p->count;
    if (i < p->count) p->value[p->count] = p->value[i];
    p->value[i] = value;
    ++p->count;
    tc_memo_put(&p->seen, value, value);
    return tc_memo_get(&p->seen, value) != 0;
}

/* An equation need not be invertible by matching. In parallel with
 * the ordinary attempts, propose a predecessor and run the actual
 * equation rules from it. Only a firing back to this exact typed
 * endpoint licenses symmetry. There is no inverse rule for a rewrite. */
static TcDecision seek_preimage(TcTerms *terms, const ProgramView *program,
                                const TcInterpretation *how, TcPremiseTable *table,
                                Demand request, TcContextMoves **moves, uint64_t *remaining) {
    table->generating = table->unresolved = true;
    if (!request.input_prefix) return TC_DECIDED_ADMITTED;
    /* A new source gets a turn with the known endpoint first. Interleave
     * every source with every prefix of its own call and filling search. */
    uint64_t turn = request.input_prefix - 1, pair = turn / 2;
    /* A conditional proof can first become available after an earlier
     * trial. Revisit growing finite sets of pairs on the odd turns. */
    if (turn & 1)
        for (uint64_t block = 1; block <= pair; block *= 2) pair -= block;
    size_t rank = (turn & 1) ? (size_t)tc_split_rank(&pair) : (size_t)pair;
    table->input_prefix = (turn & 1) ? (size_t)pair : 0;
    table->suggestion = table->input_prefix ? 0 : request.source;
    TcOpenScope scope = {request.opened, request.openings};
    TcGoal trial = {.sort = request.sort};
    TcDecision status = TC_DECIDED_ADMITTED;
    size_t n = request.preimages ? request.preimages->count : 0;
    if (rank < n) trial.source = request.preimages->value[rank];
    else status = tc_term_in_scope(terms, program, &table->supply, rank - n, request.sort,
                                   false, false, scope, &trial.source, remaining);
    if (status == TC_DECIDED_ADMITTED)
        status = tc_form_goal(terms, program, &trial, scope, remaining);
    if (status == TC_DECIDED_ADMITTED)
        status = tc_inhabitant_formed(terms, program, trial.source, request.sort, scope, remaining);
    if (status != TC_DECIDED_ADMITTED) return status;
    if (trial.source == request.source) return TC_DECIDED_DECLINED;
    ProgramView selected = *program;
    selected.displayed = trial.source;
    selected.spelling = trial.source_names;
    TcContextMoves *incoming = tc_labeled_moves_in(terms, &selected, how, trial.source, request.sort,
                                                   true, request.places, (*moves)->witness, table,
                                                   scope, table->incoming, remaining);
    if (!incoming) return TC_DECIDED_NO_MEMORY;
    status = tc_contextual_status(incoming);
    for (size_t j = 0; j < incoming->count; ++j) {
        TcContextMove move = incoming->move[j];
        if (move.value != request.source || (move.sort && move.sort != request.sort)) continue;
        if (!move.written) move.written = move.value;
        move.value = trial.source;
        move.spelling = trial.source_names;
        move.symmetric = move.formed = true;
        if (!tc_record_move(moves, move, tc_move_place(incoming, move))) {
            status = TC_DECIDED_NO_MEMORY;
            break;
        }
    }
    tc_contextual_free(incoming);
    return status;
}

static TcDecision visit(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                        TcPremiseTable *table, size_t i, bool witness, TcContextMoves **first,
                        uint64_t *remaining) {
    Demand request = table->demand[i];
    bool equation = request.relation == TC_EQUATION_EDGE;
    bool wakes_goals = !equation || table->has_paths;
    uint64_t revision = table->answer_revision;
    table->unresolved = false;
    table->generating = false;
    table->input_prefix = request.input_prefix;
    table->suggestion = request.input_prefix ? 0 : request.suggestion;
    table->wanted = request.wanted;
    TcTerm input = request.source, type = request.sort;
    TcOpenScope scope = {request.opened, request.openings};
    TcDecision status = tc_formed_in(terms, program, input, type, scope, remaining);
    if (status == TC_DECIDED_DECLINED || (status == TC_DECIDED_INTERRUPTED && *remaining)) {
        table->demand[i].settled = true;
        table->demand[i].pending = status == TC_DECIDED_INTERRUPTED;
        return TC_DECIDED_ADMITTED;
    }
    if (status != TC_DECIDED_ADMITTED) return status;
    TcInterpretation local = *how;
    local.internal = request.internal;
    ProgramView selected = *program;
    selected.displayed = input;
    selected.spelling = request.spelling;
    table->seeking = false;
    table->current = i;
    table->collecting = equation;
    if (equation && table->incoming)
        memset(table->incoming, 0, program->rules * sizeof(*table->incoming));
    TcContextMoves *moves = tc_labeled_moves_in(terms, &selected, &local, input, type, equation,
                                                request.places, witness, table, scope, NULL, remaining);
    table->collecting = false;
    if (!moves) return TC_DECIDED_NO_MEMORY;
    if (equation && table->seeking && *remaining) {
        TcDecision attempt = seek_preimage(terms, &selected, &local, table, request, &moves, remaining);
        if (attempt == TC_DECIDED_INTERRUPTED && !*remaining) status = attempt;
        if (attempt != TC_DECIDED_ADMITTED && attempt != TC_DECIDED_DECLINED &&
            attempt != TC_DECIDED_INTERRUPTED) {
            tc_contextual_free(moves);
            return attempt;
        }
    }
    for (size_t j = 0; j < moves->count; ++j) {
        TcContextMove move = moves->move[j];
        Demand *entry = &table->demand[i];
        if (!move.sort) move.sort = type;
        if ((!program->proof_alternatives || !witness) &&
            answered(entry, move.value, move.sort)) continue;
        const TcContextSelector *place = tc_move_place(moves, move);
        TcDecision target = move.formed ? TC_DECIDED_ADMITTED :
            tc_formed_in(terms, program, move.value, move.sort, scope, remaining);
        if (target == TC_DECIDED_DECLINED) continue;
        if (target == TC_DECIDED_INTERRUPTED && *remaining) { table->unresolved = true; continue; }
        if (target != TC_DECIDED_ADMITTED) { status = target; break; }
        /* A rule adds one level above its deepest premise. Other
         * answers to this request can still fit, even on a later visit. */
        if (program->proof_rank && move.premise_height >= program->proof_rank) {
            table->unresolved = true;
            continue;
        }
        move.formed = true;
        size_t prior = entry->answers;
        if (!remember(terms, program, entry, move, place, witness)) { status = TC_DECIDED_NO_MEMORY; break; }
        if (entry->answers == prior) continue;
        if ((wakes_goals && table->answer_revision == UINT64_MAX) ||
            (!i && first && !tc_record_move(first, move, place))) {
            status = TC_DECIDED_NO_MEMORY;
            break;
        }
        if (wakes_goals) ++table->answer_revision;
    }
    if (status == TC_DECIDED_ADMITTED) {
        TcDecision reading = tc_contextual_status(moves);
        if (reading == TC_DECIDED_INTERRUPTED && *remaining) table->unresolved = true;
        else if (reading != TC_DECIDED_DECLINED) status = reading;
    }
    tc_contextual_free(moves);
    if (status == TC_DECIDED_ADMITTED) {
        table->demand[i].visited = true;
        table->demand[i].settled = !table->generating && !table->with_premises[request.relation];
        table->demand[i].pending = table->unresolved;
        table->demand[i].generating = table->generating &&
            (!program->proof_rank || request.input_prefix < program->proof_rank);
        if (table->demand[i].generating) {
            if (request.input_prefix == SIZE_MAX) return TC_DECIDED_INTERRUPTED;
            table->demand[i].input_prefix = request.input_prefix + 1;
        }
        table->demand[i].answer_revision = revision;
    }
    return status;
}

/* Take one ready demand from a finite round. New calls join the next
 * round, so growing a stream cannot move the end away from the reader.
 * A local work cut retries the same demand with the larger allowance. */
TcPremiseRound tc_premise_round(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                 TcPremiseTable *table, bool witness, TcContextMoves **first, uint64_t *remaining) {
    TcPremiseRound round = {.status = TC_DECIDED_ADMITTED};
    if (table->next == table->boundary) {
        table->next = 0;
        table->boundary = table->count;
    }
    while (table->next < table->boundary) {
        size_t i = table->next;
        if (!ready(table, i)) { ++table->next; continue; }
        round.status = table->demand[i].relation < TC_EDGE_RELATIONS
            ? visit(terms, program, how, table, i, witness, first, remaining)
            : visit_reachability(terms, program, table, i, witness, remaining);
        if (round.status != TC_DECIDED_INTERRUPTED || *remaining) ++table->next;
        break;
    }
    for (size_t i = 0; i < table->count; ++i) {
        round.ready |= ready(table, i);
        round.pending |= table->demand[i].pending;
    }
    return round;
}

TcContextMoves *tc_derive_moves(TcTerms *terms, const ProgramView *program,
                                const TcInterpretation *how, TcTerm source, TcTerm sort,
                                TcPremiseRelation relation, bool witness, uint64_t *remaining) {
    TcContextMoves *result = calloc(1, sizeof(*result));
    if (!result) return NULL;
    result->witness = witness;
    if (!sort) sort = tc_formation_sort(terms, program, source, NULL, 0, remaining);
    if (!sort) { result->status = TC_DECIDED_INTERRUPTED; return result; }
    TcPremiseTable *table = tc_premise_table_new(terms, program);
    size_t root, count;
    uint32_t spelling = source == program->displayed ? program->spelling : tc_spelling(terms, source);
    if (!table || tc_request_at(terms, table, sort, source, 0, (TcOpenScope){0}, relation, how->internal,
                                TC_DECLARED_PLACES, spelling, &root, &count) != TC_STORE_READY) {
        tc_premise_table_free(table);
        result->status = TC_DECIDED_NO_MEMORY;
        return result;
    }
    TcPremiseRound round;
    do {
        round = tc_premise_round(terms, program, how, table, witness, &result, remaining);
    } while (round.ready && round.status == TC_DECIDED_ADMITTED);
    tc_premise_table_free(table);
    result->status = round.status != TC_DECIDED_ADMITTED ? round.status :
        round.pending ? TC_DECIDED_INTERRUPTED : result->count ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
    return result;
}
