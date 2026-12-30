#include "tcalc_formation.h"
#include "tcalc_derivation.h"

#include "tcalc_binder.h"
#include "tcalc_cursor.h"
#include "tcalc_collection.h"
#include "tcalc_term_memo.h"

#include <stdlib.h>
#include <string.h>

typedef struct {
    TcTerm *value;
    size_t count, capacity, preferred;
    TcTermMemo seen;
} Preimages;

/* Who goes on with the next answers of a question: a firing of a request
 * at one of its premises, or a state of a frontier. The rules of a
 * request can begin again. What waited for them before is then void. */
typedef struct {
    size_t reader, at;
    uint32_t firing, turn;
} Waiting;
typedef struct { Waiting *item; size_t count, capacity; } Readers;

/* The requests to visit stand in the rounds of the search. What a reply to
 * a judgment question sets going also stands in rounds that begin there. */
enum { SEARCH, REPLIES, ORDERS };
typedef struct { size_t round, place; } Due; /* PLACE in the queue from one, or zero */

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
    TcTermMemo seen;  /* the answers by their values, or by their proofs */
    Readers readers;
    struct TcFirings *firings;
    TcStates states;  /* of its own frontier, with answers to read */
    TcPremiseRelation relation;
    TcInternalPolicy internal;
    TcPlaces places;
    size_t input_prefix;
    uint32_t turn;    /* how often its rules began */
    Due due[ORDERS];
    bool begin;       /* its rules begin (again) at the next visit */
    bool visited, settled, pending, generating;
} Demand;

typedef struct { size_t *item, count; } Requests; /* a heap by round, and by number in it */

struct TcPremiseTable {
    Demand *demand;
    size_t count, capacity;
    size_t *slot, slots;     /* the requests by their keys */
    Requests queue[ORDERS];
    /* ROUND of the search has passed the requests before NEXT, and those
     * from BOUNDARY on join the one after it. */
    size_t round, next, boundary;
    size_t since;            /* the round after a reply for what the last visit sets going, or SIZE_MAX */
    size_t visiting, pendings;
    bool again;              /* the visited request got news for itself */
    bool replied;            /* the last visit was one of those after a reply */
    bool left, replies;      /* by the premise under evaluation, and what now waits for them */
    Readers *judgment;       /* of the judgment questions, by their ordinals */
    size_t judgments;
    TcStates states;         /* of the outermost frontier, with answers to read */
    TcReadings read;         /* by the premise under evaluation */
    bool reading, outside;
    bool with_premises[TC_EDGE_RELATIONS];
    bool unresolved, paired_equations, asks_results;
    TcTermSupply *supply;
    size_t current;  /* requests can reallocate the demand array */
    bool *incoming; /* permitted orientations for this one equation request */
    bool *cancelling; /* the rules that take a pair of constructors away, if no other equation is used */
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
    return tc_symbol_is(terms, tc_first_item(terms, form), name);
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
    /* Each generated Pi is visible to the earlier names. The last
     * name can have that spelling. See the assemble_iff theorem in
     * Machines/TelescopeCapture.lean. Preserve sequential shadowing
     * when a key repeats or an earlier binder captures a generated head. */
    if (scope.count >= 2 && tail && !terms->measure && scope.count <= UINT32_MAX &&
        scope.count <= SIZE_MAX / 2 / sizeof(TcTerm)) {
        uint32_t count = (uint32_t)scope.count;
        TcTerm stack[16];
        TcTerm *names = count <= 8 ? stack : malloc(2 * scope.count * sizeof(*names));
        if (names) {
            TcTerm *sorts = names + count;
            bool plain = true;
            for (uint32_t i = 0; i < count; ++i) {
                names[i] = scope.name[i].name;
                sorts[i] = scope.name[i].sort;
                if (!names[i] || names[i] >= tc_total_nodes(terms)) { plain = false; break; }
                if (i + 1u < count && tc_symbol_is(terms, names[i], "Pi")) { plain = false; break; }
            }
            TcTerm result = tail;
            bool ok = plain && tc_binder_capture_prefixes(terms, names, count, sorts, &result);
            if (ok) {
                TcTerm pi = symbol(terms, "Pi");
                for (uint32_t i = count; pi && result && i; --i) {
                    TcTerm body = tc_binding_form(terms, TC_BINDER_LAMBDA, &result, 1);
                    TcTerm fields[] = {pi, sorts[i-1], body};
                    result = body ? tc_expression(terms, fields, 3) : 0;
                }
                if (!pi) result = 0;
            }
            if (names != stack) free(names);
            if (ok) return result;
            if (terms->failed) return 0;
        }
    }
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
    TcTerm looked[4] = {0};  /* a scope has few sorts */
    for (size_t i = 0; i < scope.count; ++i) {
        TcTerm sort = scope.name[i].sort;
        if (sort == looked[0] || sort == looked[1] || sort == looked[2] || sort == looked[3]) continue;
        if (uses_scope_name(terms, sort, scope))
            return tc_close_telescope(terms, scope, tc_expression(terms, NULL, 0));
        looked[i % 4] = sort;
    }
    TcTerm local[8];
    TcTerm *fields = scope.count < 8 ? local : malloc((scope.count + 1) * sizeof(*fields));
    if (!fields) return 0;
    fields[0] = symbol(terms, "sorts");
    for (size_t i = 0; i < scope.count; ++i) fields[i + 1] = scope.name[i].sort;
    TcTerm result = tc_expression(terms, fields, (uint32_t)scope.count + 1);
    if (fields != local) free(fields);
    return result;
}

/* Both directions use the same outermost-first order. The sorts may
 * depend on earlier names and stay with the caller. */
static TcTerm *scope_names(TcOpenScope scope, TcTerm small[8]) {
    if (scope.count > UINT32_MAX || scope.count > SIZE_MAX / sizeof(TcTerm)) return NULL;
    TcTerm *names = scope.count <= 8 ? small : malloc(scope.count * sizeof *names);
    if (names) {
        for (size_t i = 0; i < scope.count; ++i) names[i] = scope.name[i].name;
    }
    return names;
}

static TcTerm close_scope(TcTerms *terms, TcTerm term, TcOpenScope scope) {
    if (!scope.count) return term;
    TcTerm small[8];
    TcTerm *names = scope_names(scope, small);
    if (!names) return 0;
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
    TcTerm small[8];
    TcTerm *names = scope_names(scope, small);
    if (!names) { tc_binder_free(binder); return TC_DECIDED_NO_MEMORY; }
    TcDecision status = TC_DECIDED_ADMITTED;
    for (uint32_t i = 0; i < scope.count;) {
        uint32_t used;
        term = tc_binder_open_arguments(binder, term, names + i, (uint32_t)scope.count - i, &used);
        if (!term) { status = TC_DECIDED_NO_MEMORY; break; }
        if (!used) { status = TC_DECIDED_DECLINED; break; }
        i += used;
    }
    if (names != small) free(names);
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
    if (!tc_form_head(terms, definition, "relation-table") && !tc_form_head(terms, definition, "relation-facts"))
        return TC_DECIDED_DECLINED;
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
    if (!tc_form_head(terms, table, "relation-table") && !tc_form_head(terms, table, "relation-facts"))
        return TC_DECIDED_DECLINED;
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

/* A request is made at most once, and stands in a queue at most once. So
 * the queues of a table have room for every request. */
static bool more_requests(TcPremiseTable *table) {
    if (table->count < table->capacity) return true;
    size_t capacity = table->capacity;
    Demand *demand = grow(table->demand, &capacity, sizeof(*demand));
    if (!demand) return false;
    table->demand = demand;
    if (capacity > SIZE_MAX / sizeof(size_t)) return false;
    for (int order = 0; order < ORDERS; ++order) {
        size_t *item = realloc(table->queue[order].item, capacity * sizeof(*item));
        if (!item) return false;
        table->queue[order].item = item;
    }
    table->capacity = capacity;
    return true;
}

static bool comes_before(const TcPremiseTable *table, int order, size_t a, size_t b) {
    size_t left = table->demand[a].due[order].round, right = table->demand[b].due[order].round;
    return left < right || (left == right && a < b);
}

/* Request I goes to its place in the queue, from the free place AT on. */
static void settle(TcPremiseTable *table, int order, size_t at, size_t i) {
    Requests *queue = &table->queue[order];
    for (size_t above; at && comes_before(table, order, i, queue->item[above = (at - 1) / 2]); at = above) {
        queue->item[at] = queue->item[above];
        table->demand[queue->item[at]].due[order].place = at + 1;
    }
    for (size_t below; (below = 2 * at + 1) < queue->count; at = below) {
        if (below + 1 < queue->count && comes_before(table, order, queue->item[below + 1], queue->item[below])) ++below;
        if (!comes_before(table, order, queue->item[below], i)) break;
        queue->item[at] = queue->item[below];
        table->demand[queue->item[at]].due[order].place = at + 1;
    }
    queue->item[at] = i;
    table->demand[i].due[order].place = at + 1;
}

static void join_queue(TcPremiseTable *table, int order, size_t i, size_t round) {
    Due *due = &table->demand[i].due[order];
    if (due->place && due->round <= round) return;
    due->round = round;
    settle(table, order, due->place ? due->place - 1 : table->queue[order].count++, i);
}

static void leave_queue(TcPremiseTable *table, int order, size_t i) {
    Requests *queue = &table->queue[order];
    size_t place = table->demand[i].due[order].place;
    if (!place) return;
    table->demand[i].due[order].place = 0;
    size_t last = queue->item[--queue->count];
    if (last != i) settle(table, order, place - 1, last);
}

/* A new question joins the next round, and so does news for a request that
 * this round has passed. */
static void schedule(TcPremiseTable *table, size_t i) {
    if (i == table->visiting) { table->again = true; return; }
    join_queue(table, SEARCH, i, table->round + (i < table->next || i >= table->boundary));
    if (table->since != SIZE_MAX) join_queue(table, REPLIES, i, table->since);
}

static void set_pending(TcPremiseTable *table, Demand *demand, bool pending) {
    if (demand->pending == pending) return;
    demand->pending = pending;
    if (pending) ++table->pendings;
    else --table->pendings;
}

static bool still_waits(const TcPremiseTable *table, const Waiting *waiting) {
    if (waiting->reader == TC_OUTERMOST) return true;
    const Demand *reader = &table->demand[waiting->reader];
    return reader->reach || (waiting->turn == reader->turn &&
                             tc_firing_waits_at(reader->firings, waiting->firing, waiting->at));
}

/* Before the list of a question grows, those leave it who no longer wait. */
static bool add_reader(TcPremiseTable *table, Readers *readers, Waiting waiting) {
    if (readers->count == readers->capacity) {
        size_t kept = 0;
        for (size_t i = 0; i < readers->count; ++i)
            if (still_waits(table, &readers->item[i])) readers->item[kept++] = readers->item[i];
        readers->count = kept;
        if (kept >= readers->capacity / 2) {
            Waiting *item = grow(readers->item, &readers->capacity, sizeof(*item));
            if (!item) return false;
            readers->item = item;
        }
    }
    readers->item[readers->count++] = waiting;
    return true;
}

static bool awake(TcStates *states, size_t state) {
    if (states->count == states->capacity) {
        size_t *item = grow(states->item, &states->capacity, sizeof(*item));
        if (!item) return false;
        states->item = item;
    }
    states->item[states->count++] = state;
    return true;
}

static bool wake(TcPremiseTable *table, Readers *readers) {
    size_t kept = 0, count = readers->count;
    bool ok = true;
    for (size_t i = 0; i < count; ++i) {
        Waiting waiting = readers->item[i];
        if (!still_waits(table, &waiting)) continue;
        readers->item[kept++] = waiting;
        if (waiting.reader == TC_OUTERMOST) { ok = awake(&table->states, waiting.at) && ok; continue; }
        Demand *reader = &table->demand[waiting.reader];
        if (reader->reach) ok = awake(&reader->states, waiting.at) && ok;
        else tc_wake_firing(reader->firings, waiting.firing, waiting.at);
        schedule(table, waiting.reader);
    }
    readers->count = kept;
    return ok;
}

bool tc_wake_judgment(TcPremiseTable *table, size_t ordinal) {
    size_t since = table->since;
    table->since = 0;
    bool ok = ordinal >= table->judgments || wake(table, &table->judgment[ordinal]);
    table->since = since;
    return ok;
}

bool tc_replies_later(const TcPremiseTable *table) { return !table->demand[table->current].visited; }

bool tc_after_reply(const TcPremiseTable *table) { return table->since != SIZE_MAX; }

void tc_leave_replies(TcPremiseTable *table) { table->left = true; }

bool tc_replies_left(TcPremiseTable *table) {
    bool left = table->left;
    table->left = false;
    table->replies |= left;
    return left;
}

bool tc_await(TcPremiseTable *table, size_t question, uint32_t firing, uint32_t premise) {
    Waiting waiting = {.reader = table->current, .at = premise, .firing = firing,
                       .turn = table->demand[table->current].turn};
    size_t number = question / 2;
    if (question == tc_step_question(number)) return add_reader(table, &table->demand[number].readers, waiting);
    if (number >= table->judgments) {
        size_t count = 2 * table->judgments > number ? 2 * table->judgments : number + 8;
        if (count > SIZE_MAX / sizeof(Readers)) return false;
        Readers *judgment = realloc(table->judgment, count * sizeof(*judgment));
        if (!judgment) return false;
        memset(judgment + table->judgments, 0, (count - table->judgments) * sizeof(*judgment));
        table->judgment = judgment;
        table->judgments = count;
    }
    return add_reader(table, &table->judgment[number], waiting);
}

/* A state asks its question once. Answers that are there already are read
 * in the same round. */
bool tc_follow_answers(TcPremiseTable *table, size_t request, size_t reader, size_t state) {
    Waiting waiting = {.reader = reader, .at = state};
    return add_reader(table, &table->demand[request].readers, waiting) &&
        (!table->demand[request].answers || awake(tc_awake_states(table, reader), state));
}

TcStates *tc_awake_states(TcPremiseTable *table, size_t reader) {
    return reader == TC_OUTERMOST ? &table->states : &table->demand[reader].states;
}

size_t tc_first_unread(const TcReadings *known, size_t question) {
    size_t low = 0, high = known ? known->count : 0;
    while (low < high) {
        size_t middle = low + (high - low) / 2;
        if (known->item[middle].question < question) low = middle + 1;
        else high = middle;
    }
    return known && low < known->count && known->item[low].question == question ? known->item[low].read : 0;
}

bool tc_note_reading(TcPremiseTable *table, TcReading reading) {
    if (!table->reading) return true;
    if (table->read.count == table->read.capacity) {
        TcReading *item = grow(table->read.item, &table->read.capacity, sizeof(*item));
        if (!item) return false;
        table->read.item = item;
    }
    table->read.item[table->read.count++] = reading;
    return true;
}

void tc_begin_reading(TcPremiseTable *table) {
    table->read.count = 0;
    table->left = false;
    table->reading = true;
    table->outside = table->generating;
    table->generating = false;
}

static int reading_order(const void *left, const void *right) {
    const TcReading *a = left, *b = right;
    if (a->question != b->question) return a->question < b->question ? -1 : 1;
    return a->read < b->read ? -1 : a->read > b->read;
}

const TcReadings *tc_end_reading(TcPremiseTable *table, bool *generating) {
    TcReadings *read = &table->read;
    if (read->count > 1) qsort(read->item, read->count, sizeof(*read->item), reading_order);
    size_t kept = 0;
    for (size_t i = 0; i < read->count; ++i) {
        if (kept && read->item[kept - 1].question == read->item[i].question) --kept;
        read->item[kept++] = read->item[i];
    }
    read->count = kept;
    *generating = table->generating;
    table->generating = table->outside;
    table->reading = false;
    return read;
}

struct TcFirings *tc_waiting_firings(TcPremiseTable *table) {
    Demand *demand = &table->demand[table->current];
    if (!demand->firings) demand->firings = tc_firings_new();
    return demand->firings;
}

static size_t request_place(const TcPremiseTable *table, const Demand *key) {
    uint64_t hash = (uint64_t)key->closed_source << 32 | key->closed_wanted;
    hash = (hash ^ hash >> 29) * UINT64_C(0x9e3779b97f4a7c15);
    hash ^= (uint64_t)key->sorts << 32 | (uint64_t)key->relation << 8 | (uint64_t)key->internal << 4 | key->places;
    hash = (hash ^ hash >> 30) * UINT64_C(0xbf58476d1ce4e5b9);
    return (size_t)(hash ^ hash >> 32) & (table->slots - 1);
}

static bool same_request(const Demand *a, const Demand *b) {
    return a->closed_source == b->closed_source && a->sorts == b->sorts && a->closed_wanted == b->closed_wanted &&
        a->relation == b->relation && a->internal == b->internal && a->places == b->places &&
        a->closed_sort == b->closed_sort;
}

/* The place of a request with this key, or the free one for it. */
static size_t *request_slot(TcPremiseTable *table, const Demand *key) {
    size_t at = request_place(table, key);
    while (table->slot[at] && !same_request(&table->demand[table->slot[at] - 1], key))
        at = (at + 1) & (table->slots - 1);
    return &table->slot[at];
}

static bool more_slots(TcPremiseTable *table) {
    if (table->count < table->slots / 2) return true;
    if (table->slots > SIZE_MAX / 2 / sizeof(*table->slot)) return false;
    size_t *before = table->slot, slots = table->slots;
    size_t *slot = calloc(slots ? 2 * slots : 16, sizeof(*slot));
    if (!slot) return false;
    table->slot = slot;
    table->slots = slots ? 2 * slots : 16;
    for (size_t i = 0; i < table->count; ++i) *request_slot(table, &table->demand[i]) = i + 1;
    free(before);
    return true;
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
    Demand asked = {.sort = sort, .source = source, .closed_source = closed, .closed_sort = closed_sort,
                    .wanted = wanted, .closed_wanted = closed_wanted, .sorts = sorts, .openings = scope.count,
                    .relation = relation, .internal = internal, .places = places, .begin = true};
    if (!more_requests(table) || !more_slots(table)) return TC_STORE_NO_MEMORY;
    size_t *slot = request_slot(table, &asked);
    if (*slot) {
        *request = *slot - 1;
        *answers = table->demand[*request].answers;
        return tc_note_reading(table, (TcReading){tc_step_question(*request), *answers}) ?
            TC_STORE_READY : TC_STORE_NO_MEMORY;
    }
    TcSortEntry *opened = NULL;
    if (scope.count) {
        if (scope.count > SIZE_MAX / sizeof(*opened)) return TC_STORE_NO_MEMORY;
        opened = malloc(scope.count * sizeof(*opened));
        if (!opened) return TC_STORE_NO_MEMORY;
        memcpy(opened, scope.name, scope.count * sizeof(*opened));
    }
    asked.opened = opened;
    asked.spelling = tc_spelling_parameters(terms, source, spelling);
    *answers = 0;
    *request = table->count++;
    table->demand[*request] = asked;
    *slot = table->count;
    schedule(table, *request);
    return tc_note_reading(table, (TcReading){tc_step_question(*request), 0}) ? TC_STORE_READY : TC_STORE_NO_MEMORY;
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
    TcDecision status = open_scope(terms, closed, (TcOpenScope){demand->opened, demand->openings}, &demand->suggestion);
    if (status == TC_DECIDED_ADMITTED && demand->visited && !demand->settled) {
        demand->begin = true;
        schedule(table, i);
    }
    return status;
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
    table->generating = true;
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
    table->generating = true;
    return false;
}

/* An open family requests another finite prefix. It stays runnable even
 * when no answer has been added since the last round. The proposal pass
 * at prefix zero is always tried before any generated assignment. */
TcStoreStatus tc_premise_values(TcTerms *terms, const ProgramView *program, TcPremiseTable *table,
                                TcOpenScope scope, TcTerm goal, TcTerm later,
                                TcTerm **values, size_t *count, uint64_t *remaining) {
    table->generating = true;
    *count = table->input_prefix;
    TcDecision status = tc_term_prefix(terms, program, &table->supply, scope, goal, later,
                                       *count, values, remaining);
    if (status == TC_DECIDED_ADMITTED) return TC_STORE_READY;
    return status == TC_DECIDED_NO_MEMORY ? TC_STORE_NO_MEMORY : TC_STORE_INTERRUPTED;
}

/* Answers of one value can differ in their sorts. COUNT gives how many are
 * known when none has this one. */
static bool answered(const Demand *demand, TcTerm value, TcTerm sort, uint32_t *count) {
    for (*count = 0;; ++*count) {
        TcTerm at = tc_memo_get(&demand->seen, (uint64_t)value << 32 | *count);
        if (!at) return false;
        if (demand->answer[at - 1].sort == sort) return true;
    }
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
    uint32_t known = 0;
    uint64_t key = (uint64_t)proof << 32;
    if (program->proof_alternatives && proof) {
        if (tc_memo_get(&demand->seen, key)) return true;
    } else {
        answered(demand, move.value, move.sort, &known);
        key = (uint64_t)move.value << 32 | known;
    }
    if (move.premise_height == UINT32_MAX || demand->answers >= UINT32_MAX - 1 ||
        !tc_memo_put(&demand->seen, key, (TcTerm)demand->answers + 1)) return false;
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
    table->visiting = table->since = SIZE_MAX;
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

bool tc_cancel_only(TcPremiseTable *table, const TcTerms *terms, const ProgramView *program) {
    if (!(table->cancelling = calloc(program->rules + 1, sizeof(*table->cancelling)))) return false;
    for (size_t i = 0; i < program->rules; ++i)
        table->cancelling[i] = tc_kind(terms, program->term[program->rule[i].terms]) == TC_EXPRESSION;
    return true;
}

bool tc_cancels_only(const TcPremiseTable *table) { return table->cancelling; }

void tc_premise_table_free(TcPremiseTable *table) {
    if (!table) return;
    for (size_t i = 0; i < table->count; ++i) {
        free(table->demand[i].opened);
        free(table->demand[i].answer);
        free(table->demand[i].seen.slots);
        free(table->demand[i].readers.item);
        free(table->demand[i].states.item);
        tc_firings_free(table->demand[i].firings);
        Preimages *sources = table->demand[i].preimages;
        if (sources) {
            free(sources->seen.slots);
            free(sources->value);
            free(sources);
        }
        tc_reachability_free(table->demand[i].reach);
    }
    for (size_t i = 0; i < table->judgments; ++i) free(table->judgment[i].item);
    free(table->judgment);
    free(table->states.item);
    free(table->read.item);
    free(table->slot);
    for (int order = 0; order < ORDERS; ++order) free(table->queue[order].item);
    free(table->attempted.slots);
    tc_term_supply_free(table->supply);
    free(table->incoming);
    free(table->cancelling);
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

static TcDecision visit_reachability(TcTerms *terms, const ProgramView *program, TcPremiseTable *table,
                                      size_t i, bool witness, uint64_t *remaining) {
    Demand request = table->demand[i];
    TcOpenScope scope = {request.opened, request.openings};
    if (!request.reach) {
        TcDecision status = tc_formed_in(terms, program, request.source, request.sort, scope, remaining);
        if (status == TC_DECIDED_DECLINED || (status == TC_DECIDED_INTERRUPTED && *remaining)) {
            table->demand[i].settled = true;
            set_pending(table, &table->demand[i], status == TC_DECIDED_INTERRUPTED);
            return TC_DECIDED_ADMITTED;
        }
        if (status != TC_DECIDED_ADMITTED) return status;
        request.reach = tc_reachability_new(request.sort, request.source, request.relation, request.spelling);
        if (!request.reach) return TC_DECIDED_NO_MEMORY;
        table->demand[i].reach = request.reach;
    }
    bool advanced = false, pending = false;
    TcDecision status = tc_reachability_advance(terms, program, table, i, request.reach, scope, request.internal,
                                                witness, &advanced, &pending, remaining);
    Demand *entry = &table->demand[i];
    if (pending) set_pending(table, entry, true);
    entry->answers = tc_reachability_count(request.reach);
    if (entry->answers != request.answers && !wake(table, &entry->readers)) return TC_DECIDED_NO_MEMORY;
    /* The states found now ask their own questions in the next round. */
    if (advanced) schedule(table, i);
    if (status == TC_DECIDED_ADMITTED) table->demand[i].visited = true;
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
    table->generating = true;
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

static void begin_turn(TcPremiseTable *table, const Demand *request) {
    table->unresolved = false;
    table->generating = false;
    table->input_prefix = request->input_prefix;
    table->suggestion = request->input_prefix ? 0 : request->suggestion;
    table->wanted = request->wanted;
}

/* The first visit tries the rules. A rule with premises then waits at them,
 * and a later visit goes on from the premises that got an answer. The rules
 * begin again after an interruption, or if there is more to generate beside
 * their premises. */
static TcDecision visit(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                        TcPremiseTable *table, size_t i, bool witness, TcContextMoves **first,
                        uint64_t *remaining) {
    Demand request = table->demand[i];
    bool equation = request.relation == TC_EQUATION_EDGE;
    begin_turn(table, &request);
    TcTerm input = request.source, type = request.sort;
    TcOpenScope scope = {request.opened, request.openings};
    TcDecision status = TC_DECIDED_ADMITTED;
    if (request.begin) {
        status = tc_formed_in(terms, program, input, type, scope, remaining);
        if (status == TC_DECIDED_DECLINED || (status == TC_DECIDED_INTERRUPTED && *remaining)) {
            table->demand[i].settled = true;
            set_pending(table, &table->demand[i], status == TC_DECIDED_INTERRUPTED);
            return TC_DECIDED_ADMITTED;
        }
        if (status != TC_DECIDED_ADMITTED) return status;
    }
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
    TcContextMoves *moves = NULL;
    if (!request.begin) {
        moves = tc_resume_firings(terms, &selected, &local, request.firings, table, witness, &request.begin, remaining);
        if (request.begin) {
            tc_contextual_free(moves);
            begin_turn(table, &request);
        }
    }
    if (request.begin) {
        tc_firings_clear(request.firings);
        ++table->demand[i].turn;
        moves = tc_labeled_moves_in(terms, &selected, &local, input, type, equation,
                                    request.places, witness, table, scope, equation ? table->cancelling : NULL, remaining);
    }
    table->collecting = false;
    if (!moves) { table->demand[i].begin = true; return TC_DECIDED_NO_MEMORY; }
    if (request.begin && equation && table->seeking && !table->cancelling && *remaining) {
        TcDecision attempt = seek_preimage(terms, &selected, &local, table, request, &moves, remaining);
        if (attempt == TC_DECIDED_INTERRUPTED && !*remaining) status = attempt;
        if (attempt != TC_DECIDED_ADMITTED && attempt != TC_DECIDED_DECLINED &&
            attempt != TC_DECIDED_INTERRUPTED) {
            tc_contextual_free(moves);
            table->demand[i].begin = true;
            return attempt;
        }
    }
    for (size_t j = 0; j < moves->count; ++j) {
        TcContextMove move = moves->move[j];
        Demand *entry = &table->demand[i];
        uint32_t known;
        if (!move.sort) move.sort = type;
        if ((!program->proof_alternatives || !witness) &&
            answered(entry, move.value, move.sort, &known)) continue;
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
        if (!i && first && !tc_record_move(first, move, place)) {
            status = TC_DECIDED_NO_MEMORY;
            break;
        }
    }
    if (table->demand[i].answers != request.answers && !wake(table, &table->demand[i].readers))
        status = TC_DECIDED_NO_MEMORY;
    if (status == TC_DECIDED_ADMITTED) {
        TcDecision reading = tc_contextual_status(moves);
        if (reading == TC_DECIDED_INTERRUPTED && *remaining) table->unresolved = true;
        else if (reading != TC_DECIDED_DECLINED) status = reading;
    }
    tc_contextual_free(moves);
    Demand *entry = &table->demand[i];
    entry->begin = status != TC_DECIDED_ADMITTED || table->generating;
    if (status == TC_DECIDED_ADMITTED) {
        bool generating = table->generating || tc_firings_generate(entry->firings);
        entry->visited = true;
        entry->settled = !generating && !table->with_premises[request.relation];
        entry->generating = generating && (!program->proof_rank || request.input_prefix < program->proof_rank);
        /* what an earlier visit left undecided is not looked at again, but for more proposals each one asks */
        set_pending(table, entry, table->unresolved || generating != entry->generating || (entry->pending && !request.begin));
        if (entry->generating) {
            if (request.input_prefix == SIZE_MAX) return TC_DECIDED_INTERRUPTED;
            entry->input_prefix = request.input_prefix + 1;
        }
    }
    return status;
}

/* Visit the first request of a finite round. New calls join the next round,
 * so growing a stream cannot move the end away from the reader. The rounds
 * can grow long before a reply comes. What it sets going then has every
 * second visit, the nearest to the reply first, so it waits neither for the
 * round to end nor keeps the round waiting. A local work cut retries the
 * same request with the larger allowance. */
TcPremiseRound tc_premise_round(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                 TcPremiseTable *table, bool witness, TcContextMoves **first, uint64_t *remaining) {
    TcPremiseRound round = {.status = TC_DECIDED_ADMITTED};
    int order = table->queue[REPLIES].count && !table->replied ? REPLIES : SEARCH;
    size_t i = table->queue[order].count ? table->queue[order].item[0] : SIZE_MAX;
    /* A visit takes a turn, and its scope is opened and closed again. */
    uint64_t turn = i == SIZE_MAX ? 0 : 1 + (uint64_t)table->demand[i].openings;
    if (turn > *remaining) {
        *remaining = 0;
        round.status = TC_DECIDED_INTERRUPTED;
        round.cut = true;
    } else if (turn) {
        *remaining -= turn;
        const Due *due = table->demand[i].due;
        if (order == SEARCH) {
            if (due[SEARCH].round != table->round) table->boundary = table->count;
            table->round = due[SEARCH].round;
            table->next = i;
        }
        table->since = due[REPLIES].place ? due[REPLIES].round + 1 : SIZE_MAX;
        table->visiting = i;
        table->again = table->replies = false;
        round.status = table->demand[i].relation < TC_EDGE_RELATIONS
            ? visit(terms, program, how, table, i, witness, first, remaining)
            : visit_reachability(terms, program, table, i, witness, remaining);
        table->visiting = SIZE_MAX;
        round.cut = round.status == TC_DECIDED_INTERRUPTED && !*remaining;
        if (!round.cut) {
            for (int from = 0; from < ORDERS; ++from) leave_queue(table, from, i);
            if (order == SEARCH) table->next = i + 1;
            table->replied = order == REPLIES;
            if (table->replies) join_queue(table, REPLIES, i, 0);
            if (table->again || table->replies || table->demand[i].generating) schedule(table, i);
        }
    }
    round.ready = table->queue[SEARCH].count != 0;
    round.pending = table->pendings != 0;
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
