#include "tcalc_derivation.h"

#include "tcalc_binder.h"
#include "tcalc_collection.h"
#include "tcalc_scoped.h"

#include <stdlib.h>
#include <string.h>

typedef struct {
    TcTerm sort, source, closed_source, closed_sort, sorts;
    TcSortEntry *opened;
    size_t openings;
    TcPremiseAnswer *answer;
    size_t answers, capacity;
    uint64_t step_revision;
    TcEdgeRelation relation;
    bool visited, settled, pending;
} Demand;

struct TcPremiseTable {
    Demand *demand;
    size_t count, capacity, equation_next;
    uint64_t step_revision;
    bool with_premises[TC_EDGE_RELATIONS];
    bool unresolved;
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

static TcTerm symbol(TcTerms *terms, const char *name) {
    return tc_symbol(terms, name, strlen(name));
}

TcTerm tc_encode_endpoint_sorts(TcTerms *terms, TcTerm source, TcTerm target) {
    if (source == target) return source;
    TcTerm fields[] = {symbol(terms, "sorts"), source, target};
    return tc_expression(terms, fields, 3);
}

bool tc_decode_endpoint_sorts(const TcTerms *terms, TcTerm form, TcTerm *source, TcTerm *target) {
    if (!form) return false;
    if (!tc_form_head(terms, form, "sorts")) {
        *source = *target = form;
        return true;
    }
    if (tc_length(terms, form) != 3) return false;
    *source = tc_item(terms, form, 1);
    *target = tc_item(terms, form, 2);
    return true;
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

static TcTerm scope_sorts(TcTerms *terms, TcOpenScope scope) {
    if (scope.count >= UINT32_MAX || scope.count >= SIZE_MAX / sizeof(TcTerm)) return 0;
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
    for (size_t i = scope.count; i > 0 && term; --i)
        term = tc_scoped_abstract(terms, scope.name[i - 1].name, term);
    return term;
}

static TcTerm scope_form(TcTerms *terms, TcTerm sorts, TcTerm closure) {
    TcTerm fields[] = {symbol(terms, "scope"), sorts, closure};
    return tc_expression(terms, fields, 3);
}

TcTerm tc_close_premise_scope(TcTerms *terms, TcTerm term, TcOpenScope scope) {
    if (!scope.count) return term;
    return scope_form(terms, scope_sorts(terms, scope), close_scope(terms, term, scope));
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

static bool proof_sorts(const TcTerms *terms, TcTerm proof, TcTerm *sorts) {
    if (tc_length(terms, proof) != 3 || !tc_form_head(terms, proof, "scope")) return false;
    *sorts = tc_item(terms, proof, 1);
    return tc_form_head(terms, *sorts, "sorts") && tc_length(terms, *sorts) > 1;
}

TcDecision tc_open_premise_proof(TcTerms *terms, TcTerm proof, TcOpenScope scope, TcTerm *claim) {
    TcTerm sorts;
    if (!scope.count) {
        if (tc_form_head(terms, proof, "scope")) return TC_DECIDED_DECLINED;
        *claim = proof;
        return TC_DECIDED_ADMITTED;
    }
    if (!proof_sorts(terms, proof, &sorts) || tc_length(terms, sorts) - 1 != scope.count)
        return TC_DECIDED_DECLINED;
    for (size_t i = 0; i < scope.count; ++i)
        if (scope.name[i].sort != tc_item(terms, sorts, (uint32_t)i + 1)) return TC_DECIDED_DECLINED;
    return open_scope(terms, tc_item(terms, proof, 2), scope, claim);
}

TcDecision tc_fresh_proof_scope(TcTerms *terms, TcTerm proof, TcSortEntry **names, size_t *count) {
    *names = NULL;
    *count = 0;
    if (!tc_form_head(terms, proof, "scope")) return TC_DECIDED_ADMITTED;
    TcTerm sorts;
    if (!proof_sorts(terms, proof, &sorts)) return TC_DECIDED_DECLINED;
    size_t length = tc_length(terms, sorts) - 1;
    TcSortEntry *entries = calloc(length, sizeof(*entries));
    if (!entries) return TC_DECIDED_NO_MEMORY;
    for (uint32_t i = 0; i < length; ++i) {
        TcTerm sort = tc_item(terms, sorts, i + 1);
        if (!tc_ground(terms, sort)) { free(entries); return TC_DECIDED_DECLINED; }
        TcTerm name = tc_private_name(terms);
        if (!name) { free(entries); return TC_DECIDED_NO_MEMORY; }
        entries[i] = (TcSortEntry){name, sort};
    }
    *names = entries;
    *count = length;
    return TC_DECIDED_ADMITTED;
}

TcTerm tc_relation_table(const TcTerms *terms, const ProgramView *program, TcTerm name, TcTerm sorts) {
    for (size_t i = 0; i < program->relations; ++i) {
        TcTerm table = program->relation[i];
        if (tc_item(terms, table, 1) == name && tc_item(terms, table, 2) == sorts) return table;
    }
    return 0;
}

bool tc_relation_endpoint(const TcTerms *terms, TcTerm form, TcRelationEndpoint *endpoint) {
    uint32_t length = tc_length(terms, form);
    if (length < 3) return false;
    TcTerm sort = tc_item(terms, form, 1), head = tc_item(terms, form, 2);
    if (!tc_ground(terms, sort) || tc_has_binding(terms, sort)) return false;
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
        if (tc_formation_sort(terms, program, endpoint.head, NULL, 0) != endpoint.sort) return false;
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
    if (!tc_form_head(terms, sorts, "sorts") || tc_has_binding(terms, sorts)) return TC_DECIDED_DECLINED;
    if (tc_form_head(terms, definition, "relation-step")) return check_relation_step(terms, program, definition);
    if (tc_form_head(terms, definition, "collection-members")) {
        if (tc_length(terms, definition) != 3 || tc_length(terms, sorts) != 3) return TC_DECIDED_DECLINED;
        TcTerm collection = tc_item(terms, sorts, 1);
        return tc_length(terms, collection) == 2 && tc_builtin_collection_kind(terms, collection) &&
            tc_item(terms, collection, 1) == tc_item(terms, sorts, 2) ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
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

TcDecision tc_check_relation_fact(const TcTerms *terms, const ProgramView *program, TcTerm fact, uint64_t *remaining) {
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
    size_t tail = move.cut ? 2 : 1;
    if (move.depth > UINT32_MAX - tail || move.depth > SIZE_MAX / sizeof(TcTerm) - tail) return 0;
    size_t length = move.depth + tail;
    TcTerm small[8];
    TcTerm *ports = length <= 8 ? small : malloc(length * sizeof(*ports));
    if (!ports) return 0;
    ports[0] = symbol(terms, "at");
    for (size_t i = 0; i < move.depth; ++i) {
        TcTerm port = tc_integer(terms, place[i].port);
        if (place[i].keep) {
            TcTerm selector[] = {symbol(terms, "keep"), port};
            port = tc_expression(terms, selector, 2);
        }
        ports[i + 1] = port;
    }
    if (move.cut) ports[length - 1] = move.cut;
    TcTerm address = tc_expression(terms, ports, (uint32_t)length);
    if (ports != small) free(ports);
    TcStoredRule rule = program->rule[move.rule];
    const char *direction = rule.direction == TC_FORWARD ? "forward" :
                            rule.direction == TC_REVERSE ? "reverse" : "rewrite";
    const char *label = program->name + rule.name;
    TcTerm fields[] = {symbol(terms, direction), tc_string(terms, label, strlen(label)),
                       address, move.value, move.premises};
    return tc_expression(terms, fields, move.premises ? 5 : 4);
}

TcStoreStatus tc_premise_request(TcTerms *terms, TcPremiseTable *table, TcTerm sort, TcTerm source,
                                   TcOpenScope scope, TcEdgeRelation relation, size_t *request, size_t *answers) {
    TcTerm sorts = scope.count ? scope_sorts(terms, scope) : 0;
    if (scope.count && !sorts) return TC_STORE_NO_MEMORY;
    TcTerm closed = close_scope(terms, source, scope);
    TcTerm closed_sort = close_scope(terms, sort, scope);
    if (!closed || !closed_sort) return TC_STORE_NO_MEMORY;
    for (size_t i = 0; i < table->count; ++i) {
        Demand *entry = &table->demand[i];
        if (entry->closed_source != closed || entry->closed_sort != closed_sort || entry->sorts != sorts ||
            entry->relation != relation) continue;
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
    table->demand[*request] = (Demand){.sort = sort, .source = source, .closed_source = closed, .closed_sort = closed_sort,
                                     .sorts = sorts, .opened = opened, .openings = scope.count, .relation = relation};
    return TC_STORE_READY;
}

TcPremiseAnswer tc_premise_answer(TcTerms *terms, const TcPremiseTable *table, size_t request, size_t index,
                                  TcOpenScope scope) {
    TcPremiseAnswer answer = table->demand[request].answer[index];
    if (open_scope(terms, answer.statement, scope, &answer.statement) != TC_DECIDED_ADMITTED)
        return (TcPremiseAnswer){0};
    answer.output = tc_item(terms, answer.statement, 3);
    TcTerm source_sort;
    if (!tc_decode_endpoint_sorts(terms, tc_item(terms, answer.statement, 1), &source_sort, &answer.sort))
        return (TcPremiseAnswer){0};
    return answer;
}

void tc_premise_unresolved(TcPremiseTable *table) {
    table->unresolved = true;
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
    TcTerm head = symbol(terms, demand->relation == TC_STEP_EDGE ? "step" : "equation-step");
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
    demand->answer[demand->answers++] = (TcPremiseAnswer){statement, proof, move.value, move.sort};
    return true;
}

TcPremiseTable *tc_premise_table_new(const ProgramView *program) {
    TcPremiseTable *table = calloc(1, sizeof(*table));
    if (!table) return NULL;
    for (size_t i = 0; i < program->rules; ++i) {
        TcStoredRule rule = program->rule[i];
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
    }
    free(table->demand);
    free(table);
}

size_t tc_premise_answer_count(const TcPremiseTable *table, size_t request) {
    return table->demand[request].answers;
}

/* Premises read proper step answers in the fixed presentation. A request
 * can be revisited when one of those answers arrives. */
static bool ready(const TcPremiseTable *table, size_t i) {
    const Demand *demand = &table->demand[i];
    return !demand->settled && (!demand->visited || demand->step_revision != table->step_revision);
}

static TcDecision visit(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                        TcPremiseTable *table, size_t i, bool witness, TcContextMoves **first,
                        uint64_t *remaining) {
    Demand request = table->demand[i];
    bool equation = request.relation == TC_EQUATION_EDGE;
    uint64_t revision = table->step_revision;
    table->unresolved = false;
    TcTerm input = request.source, type = request.sort;
    TcOpenScope scope = {request.opened, request.openings};
    TcDecision status = tc_formed_in(terms, program, input, type, scope, remaining);
    if (status == TC_DECIDED_DECLINED || (status == TC_DECIDED_INTERRUPTED && *remaining)) {
        table->demand[i].settled = true;
        table->demand[i].pending = status == TC_DECIDED_INTERRUPTED;
        return TC_DECIDED_ADMITTED;
    }
    if (status != TC_DECIDED_ADMITTED) return status;
    TcContextMoves *moves = tc_labeled_moves_in(terms, program, how, input, type, equation, witness, table, scope, remaining);
    if (!moves) return TC_DECIDED_NO_MEMORY;
    for (size_t j = 0; j < moves->count; ++j) {
        TcContextMove move = moves->move[j];
        Demand *entry = &table->demand[i];
        if (!move.sort) move.sort = type;
        if (answered(entry, move.value, move.sort)) continue;
        const TcContextSelector *place = tc_move_place(moves, move);
        TcDecision target = move.formed ? TC_DECIDED_ADMITTED :
            tc_formed_in(terms, program, move.value, move.sort, scope, remaining);
        if (target == TC_DECIDED_DECLINED) continue;
        if (target == TC_DECIDED_INTERRUPTED && *remaining) { table->unresolved = true; continue; }
        if (target != TC_DECIDED_ADMITTED) { status = target; break; }
        move.formed = true;
        if ((!equation && table->step_revision == UINT64_MAX) ||
            !remember(terms, program, entry, move, place, witness) ||
            (!i && first && !tc_record_move(first, move, place))) {
            status = TC_DECIDED_NO_MEMORY;
            break;
        }
        if (!equation) ++table->step_revision;
    }
    if (status == TC_DECIDED_ADMITTED) {
        TcDecision reading = tc_contextual_status(moves);
        if (reading == TC_DECIDED_INTERRUPTED && *remaining) table->unresolved = true;
        else if (reading != TC_DECIDED_DECLINED) status = reading;
    }
    tc_contextual_free(moves);
    if (status == TC_DECIDED_ADMITTED) {
        table->demand[i].visited = true;
        table->demand[i].settled = !table->with_premises[request.relation];
        table->demand[i].pending = table->unresolved;
        table->demand[i].step_revision = revision;
    }
    return status;
}

/* Visit the ready step requests, then give one ready equation request a
 * turn. A large conversion class cannot prevent a pending call from running. */
TcPremiseRound tc_premise_round(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                 TcPremiseTable *table, bool witness, TcContextMoves **first, uint64_t *remaining) {
    TcPremiseRound round = {.status = TC_DECIDED_ADMITTED};
    size_t requests = table->count;
    for (size_t i = 0; i < requests && round.status == TC_DECIDED_ADMITTED; ++i)
        if (table->demand[i].relation == TC_STEP_EDGE && ready(table, i))
            round.status = visit(terms, program, how, table, i, witness, first, remaining);
    size_t next = table->equation_next < requests ? table->equation_next : 0;
    for (size_t seen = 0; seen < requests && round.status == TC_DECIDED_ADMITTED; ++seen) {
        size_t i = next++;
        if (next == requests) next = 0;
        if (table->demand[i].relation != TC_EQUATION_EDGE || !ready(table, i)) continue;
        table->equation_next = i + 1;
        round.status = visit(terms, program, how, table, i, witness, first, remaining);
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
                                TcEdgeRelation relation, bool witness, uint64_t *remaining) {
    TcContextMoves *result = calloc(1, sizeof(*result));
    if (!result) return NULL;
    result->witness = witness;
    if (!sort) sort = tc_formation_sort(terms, program, source, NULL, 0);
    if (!sort) { result->status = TC_DECIDED_INTERRUPTED; return result; }
    TcPremiseTable *table = tc_premise_table_new(program);
    size_t root, count;
    if (!table || tc_premise_request(terms, table, sort, source, (TcOpenScope){0}, relation, &root, &count) != TC_STORE_READY) {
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
