#include "tcalc_context.h"
#include "tcalc_collection.h"
#include "tcalc_derivation.h"
#include "tcalc_formation.h"

#include <stdlib.h>
#include <string.h>

typedef enum {
    BEFORE_REWRITE = 1,
    AFTER_REWRITE = 2,
    FROM_TARGET = 4
} ProofPhase;

typedef struct {
    TcTerm value, edge;
    size_t parent;
    size_t request[TC_EDGE_RELATIONS], consumed[TC_EDGE_RELATIONS];
    ProofPhase phase;
} ProofNode;

typedef struct {
    ProofNode *nodes;
    size_t count, capacity, asked;
    unsigned char *seen;
    size_t seen_count;
} ProofSearch;

typedef struct {
    size_t source, target;
} ProofJoin;

static bool word(const TcTerms *terms, TcTerm term, const char *name) {
    if (tc_kind(terms, term) != TC_SYMBOL) return false;
    size_t length;
    const char *text = tc_bytes(terms, term, &length);
    return length == strlen(name) && !memcmp(name, text, length);
}

static TcDecision normal_formed(TcTerms *terms, const ProgramView *program, TcTerm *value,
                                 TcTerm sort, TcOpenScope scope, uint64_t *remaining) {
    TcTerm written = *value;
    TcDecision status = tc_formed_in(terms, program, written, sort, scope, remaining);
    if (status != TC_DECIDED_ADMITTED) return status;
    status = tc_normalize_value(terms, written, false, program, value, remaining);
    if (status != TC_DECIDED_ADMITTED || *value == written) return status;
    return tc_formed_in(terms, program, *value, sort, scope, remaining);
}

static bool symmetric_edge(const TcTerms *terms, TcTerm edge) {
    return tc_form_head(terms, edge, "symmetry") && tc_length(terms, edge) == 3;
}

static TcDecision replay_proof(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                               TcGoal goal, TcOpenScope scope, const TcProofRead *read,
                               TcTerm *edges, uint64_t *remaining) {
    if (!tc_form_head(terms, goal.witness, "witness")) return TC_DECIDED_DECLINED;
    TcTerm current = goal.source;
    bool stepped = false;
    for (uint32_t i = 1; i < tc_length(terms, goal.witness); ++i) {
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        --*remaining;
        TcTerm edge = tc_item(terms, goal.witness, i);
        TcTerm source_sort = stepped ? goal.target_sort : goal.sort;
        if (tc_form_head(terms, edge, "structural") && tc_length(terms, edge) == 2) {
            TcTerm written = tc_item(terms, edge, 1);
            TcDecision status = normal_formed(terms, program, &written, source_sort, scope, remaining);
            if (status != TC_DECIDED_ADMITTED) return status;
            if (written != current) return TC_DECIDED_DECLINED;
            if (edges) edges[i] = edge;
            continue;
        }
        bool inverse = symmetric_edge(terms, edge);
        TcTerm source = inverse ? tc_item(terms, edge, 1) : current;
        if (inverse) edge = tc_item(terms, edge, 2);
        if (tc_kind(terms, edge) != TC_EXPRESSION) return TC_DECIDED_DECLINED;
        uint32_t fields = tc_length(terms, edge);
        if (fields != 4 && fields != 5) return TC_DECIDED_DECLINED;
        TcTerm premises = fields == 5 ? tc_item(terms, edge, 4) : 0;
        if (premises && (!tc_form_head(terms, premises, "premises") || tc_length(terms, premises) < 2))
            return TC_DECIDED_DECLINED;
        TcDirection direction;
        TcTerm action = tc_item(terms, edge, 0);
        if (word(terms, action, "forward")) direction = TC_FORWARD;
        else if (word(terms, action, "reverse")) direction = TC_REVERSE;
        else if (word(terms, action, "rewrite") && goal.step && !stepped && !inverse) {
            direction = TC_REWRITE;
            stepped = true;
        } else return TC_DECIDED_DECLINED;
        TcTerm target_sort = stepped ? goal.target_sort : goal.sort;
        TcTerm label = tc_item(terms, edge, 1);
        TcTerm address = tc_item(terms, edge, 2);
        if (!tc_form_head(terms, address, "at")) return TC_DECIDED_DECLINED;
        uint32_t first = 1, end = tc_length(terms, address);
        TcTerm representative = end > first ? tc_item(terms, address, first) : 0;
        if (tc_form_head(terms, representative, "in") && tc_length(terms, representative) == 2) {
            representative = tc_item(terms, representative, 1);
            ++first;
        } else representative = 0;
        TcTerm cut = 0;
        if (end > first) {
            TcTerm last = tc_item(terms, address, end - 1);
            if (tc_form_head(terms, last, "cut") || tc_form_head(terms, last, "segment")) {
                cut = last;
                --end;
            }
        }
        size_t depth = end - first;
        if (depth > SIZE_MAX / sizeof(TcContextSelector)) return TC_DECIDED_NO_MEMORY;
        TcContextSelector local[8];
        TcContextSelector *path = depth <= 8 ? local : malloc(depth * sizeof(*path));
        if (!path) return TC_DECIDED_NO_MEMORY;
        bool valid = true;
        for (size_t j = 0; valid && j < depth; ++j) {
            TcTerm port = tc_item(terms, address, (uint32_t)j + first);
            bool keep = tc_form_head(terms, port, "keep") && tc_length(terms, port) == 2;
            if (keep) port = tc_item(terms, port, 1);
            valid = tc_kind(terms, port) == TC_INTEGER && tc_value(terms, port) >= 0 && tc_value(terms, port) < UINT32_MAX;
            if (valid) path[j] = (TcContextSelector){.port = (uint32_t)tc_value(terms, port), .keep = keep};
        }
        TcTerm written = tc_item(terms, edge, 3), target = written;
        TcDecision status = valid ? normal_formed(terms, program, &target, target_sort, scope, remaining) :
            TC_DECIDED_DECLINED;
        if (status == TC_DECIDED_ADMITTED && inverse)
            status = target == current ? normal_formed(terms, program, &source, source_sort, scope, remaining) :
                TC_DECIDED_DECLINED;
        if (status == TC_DECIDED_ADMITTED && representative) {
            TcTerm normalized = representative;
            status = normal_formed(terms, program, &normalized, source_sort, scope, remaining);
            if (status == TC_DECIDED_ADMITTED && normalized != source) status = TC_DECIDED_DECLINED;
        }
        if (status == TC_DECIDED_ADMITTED)
            status = tc_replay_move(terms, program, how, representative ? representative : source,
                                    source_sort, written, target, target_sort, direction, label,
                                    path, depth, cut, premises, scope, read, representative != 0,
                                    edges ? &edges[i] : NULL, remaining);
        if (path != local) free(path);
        if (status != TC_DECIDED_ADMITTED) return status;
        if (representative && edges) {
            TcTerm reading[5];
            uint32_t length = tc_length(terms, edges[i]);
            for (uint32_t j = 0; j < length; ++j) reading[j] = tc_item(terms, edges[i], j);
            reading[2] = address;
            edges[i] = tc_expression(terms, reading, length);
            if (!edges[i]) return TC_DECIDED_NO_MEMORY;
        }
        if (inverse && edges) {
            TcTerm reversed[] = {tc_symbol(terms, "symmetry", 8), source, edges[i]};
            edges[i] = tc_expression(terms, reversed, 3);
            if (!edges[i]) return TC_DECIDED_NO_MEMORY;
        }
        current = inverse ? source : target;
    }
    return stepped == goal.step && current == goal.target ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
}

typedef struct {
    TcGoal goal;
    TcTerm claim, each;
    uint32_t edge, premise;
    TcSortEntry *opened;
    size_t openings;
} ReplayFrame;

static TcDecision replay_frame(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                const ReplayFrame *frame, TcOpenScope root, const TcProofRead *read, TcTerm *result,
                                uint64_t *remaining) {
    TcOpenScope scope = frame->claim ? (TcOpenScope){frame->opened, frame->openings} : root;
    TcGoal goal = frame->goal;
    uint32_t count = tc_length(terms, goal.witness);
    TcTerm *edges = read && count ? calloc(count, sizeof(*edges)) : NULL;
    if (read && count && !edges) return TC_DECIDED_NO_MEMORY;
    TcDecision status = replay_proof(terms, program, how, goal, scope, read, edges, remaining);
    if (status == TC_DECIDED_ADMITTED && edges) {
        edges[0] = tc_item(terms, goal.witness, 0);
        *result = tc_expression(terms, edges, count);
        if (frame->claim && *result) {
            TcTerm fields[] = {tc_symbol(terms, "step", 4), tc_encode_endpoint_sorts(terms, goal.sort, goal.target_sort),
                               goal.source, goal.target, *result};
            TcTerm claim = tc_expression(terms, fields, 5);
            *result = claim ? tc_close_premise_scope(terms, claim, scope) : 0;
        }
        if (!*result) status = TC_DECIDED_NO_MEMORY;
    }
    free(edges);
    return status;
}

static TcDecision replay_child(TcTerms *terms, const ProgramView *program, TcTerm proof,
                                ReplayFrame *frame, uint64_t *remaining) {
    TcDecision status = tc_fresh_proof_scope(terms, proof, &frame->opened, &frame->openings);
    if (status != TC_DECIDED_ADMITTED) return status;
    TcOpenScope scope = {frame->opened, frame->openings};
    TcTerm claim;
    status = tc_open_premise_proof(terms, proof, scope, &claim);
    if (status != TC_DECIDED_ADMITTED) return status;
    if (!tc_form_head(terms, claim, "step") || tc_length(terms, claim) != 5) return TC_DECIDED_DECLINED;
    TcTerm path = tc_item(terms, claim, 4);
    /* A raw step premise cites one authored rewrite. Conversion belongs
     * to the enclosing observation. */
    if (!tc_form_head(terms, path, "witness") || tc_length(terms, path) != 2 ||
        !tc_form_head(terms, tc_item(terms, path, 1), "rewrite")) return TC_DECIDED_DECLINED;
    frame->claim = proof;
    frame->edge = frame->premise = 1;
    frame->goal = (TcGoal){.source = tc_item(terms, claim, 2), .target = tc_item(terms, claim, 3),
                           .step = true, .witness = path};
    if (!tc_decode_endpoint_sorts(terms, tc_item(terms, claim, 1), &frame->goal.sort, &frame->goal.target_sort))
        return TC_DECIDED_DECLINED;
    status = normal_formed(terms, program, &frame->goal.source, frame->goal.sort, scope, remaining);
    return status == TC_DECIDED_ADMITTED ?
        normal_formed(terms, program, &frame->goal.target, frame->goal.target_sort, scope, remaining) : status;
}

/* Check each child's claim before the caller can consume its conclusion.
 * The term arena shares repeated children. Their uses remain ordered. */
static TcDecision replay_with_premises(TcTerms *terms, const ProgramView *program,
                                        const TcInterpretation *how, TcGoal goal, TcOpenScope scope,
                                        uint64_t *remaining, TcTerm *reading) {
    size_t capacity = 8, count = 1, nodes = terms->nodes;
    ReplayFrame *stack = malloc(capacity * sizeof(*stack));
    bool *checked = calloc(nodes, sizeof(*checked));
    TcProofRead read = {.citation = reading ? calloc(nodes, sizeof(*read.citation)) : NULL, .count = nodes};
    if (!stack || !checked || (reading && !read.citation)) {
        free(read.citation);
        free(stack);
        free(checked);
        return TC_DECIDED_NO_MEMORY;
    }
    TcTerm witness = 0;
    stack[0] = (ReplayFrame){.goal = goal, .edge = 1, .premise = 1};
    TcDecision status = TC_DECIDED_ADMITTED;
    while (count && status == TC_DECIDED_ADMITTED) {
        ReplayFrame *frame = &stack[count - 1];
        TcTerm premises;
        if (frame->each) {
            premises = frame->each;
            if (frame->premise >= tc_length(terms, premises)) {
                checked[frame->claim] = true;
                --count;
                continue;
            }
        } else if (frame->edge >= tc_length(terms, frame->goal.witness)) {
            TcTerm expanded = 0;
            status = replay_frame(terms, program, how, frame, scope, reading ? &read : NULL, &expanded, remaining);
            if (status == TC_DECIDED_ADMITTED) {
                if (frame->claim) {
                    checked[frame->claim] = true;
                    if (read.citation) read.citation[frame->claim] = expanded;
                } else witness = expanded;
            }
            free(frame->opened);
            --count;
            continue;
        } else {
            TcTerm edge = tc_item(terms, frame->goal.witness, frame->edge);
            if (symmetric_edge(terms, edge)) edge = tc_item(terms, edge, 2);
            premises = tc_length(terms, edge) == 5 ? tc_item(terms, edge, 4) : 0;
            if (!premises || frame->premise >= tc_length(terms, premises)) {
                ++frame->edge;
                frame->premise = 1;
                continue;
            }
        }
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
        --*remaining;
        TcTerm claim = tc_item(terms, premises, frame->premise++);
        if (!claim || claim >= nodes) {
            status = TC_DECIDED_DECLINED;
            break;
        }
        if (checked[claim]) continue;
        if (tc_form_head(terms, claim, "fresh-proof") && tc_length(terms, claim) == 1) continue;
        if (tc_form_head(terms, claim, "member-proof") && tc_length(terms, claim) == 2) continue;
        if (tc_form_head(terms, claim, "fact")) {
            status = tc_check_relation_fact(terms, program, claim, remaining);
            if (status == TC_DECIDED_ADMITTED) checked[claim] = true;
            continue;
        }
        if (count == capacity) {
            if (capacity > SIZE_MAX / 2 / sizeof(*stack)) { status = TC_DECIDED_NO_MEMORY; break; }
            capacity *= 2;
            ReplayFrame *grown = realloc(stack, capacity * sizeof(*grown));
            if (!grown) { status = TC_DECIDED_NO_MEMORY; break; }
            stack = grown;
        }
        if (tc_form_head(terms, claim, "each-proof"))
            stack[count] = (ReplayFrame){.claim = claim, .each = claim, .premise = 1};
        else {
            stack[count] = (ReplayFrame){0};
            status = replay_child(terms, program, claim, &stack[count], remaining);
        }
        ++count;
    }
    for (size_t i = 0; i < count; ++i) free(stack[i].opened);
    free(read.citation);
    free(stack);
    free(checked);
    if (status == TC_DECIDED_ADMITTED && reading) *reading = witness;
    return status;
}

static void proof_free(ProofSearch *search) {
    free(search->nodes);
    free(search->seen);
}

/* A value can be reached before or after a rewrite, or by equations from
 * the requested target. Each of these visits keeps its own predecessor. */
static bool discover(ProofSearch *search, TcTerm value, ProofPhase phase, size_t parent, TcTerm edge) {
    if (value >= search->seen_count) {
        size_t count = (size_t)value + 1;
        if (!count) return false;
        if (count < SIZE_MAX / 2) count *= 2;
        unsigned char *grown = realloc(search->seen, count);
        if (!grown) return false;
        memset(grown + search->seen_count, 0, count - search->seen_count);
        search->seen = grown;
        search->seen_count = count;
    }
    if (search->seen[value] & phase) return true;
    if (search->count == search->capacity) {
        if (search->capacity > SIZE_MAX / 2 / sizeof(*search->nodes)) return false;
        size_t capacity = search->capacity ? 2 * search->capacity : 16;
        ProofNode *grown = realloc(search->nodes, capacity * sizeof(*grown));
        if (!grown) return false;
        search->nodes = grown;
        search->capacity = capacity;
    }
    search->seen[value] |= (unsigned char)phase;
    search->nodes[search->count++] = (ProofNode){.value = value, .edge = edge, .parent = parent,
        .request = {[TC_STEP_EDGE] = SIZE_MAX, [TC_EQUATION_EDGE] = SIZE_MAX}, .phase = phase};
    return true;
}

static TcTerm build_witness(TcTerms *terms, const ProofSearch *search, ProofJoin join) {
    size_t before = 1, count = 0;
    for (size_t i = join.source; search->nodes[i].parent != SIZE_MAX; i = search->nodes[i].parent) ++before;
    for (size_t i = join.target; i != SIZE_MAX && search->nodes[i].parent != SIZE_MAX; i = search->nodes[i].parent) ++count;
    if (count > UINT32_MAX || before > UINT32_MAX - count || before + count > SIZE_MAX / sizeof(TcTerm))
        return 0;
    count += before;
    TcTerm *path = calloc(count, sizeof(*path));
    if (!path) return 0;
    path[0] = tc_symbol(terms, "witness", 7);
    for (size_t i = join.source, j = before; j > 1; i = search->nodes[i].parent)
        path[--j] = search->nodes[i].edge;
    for (size_t i = join.target, j = before; j < count; i = search->nodes[i].parent) {
        ProofNode node = search->nodes[i];
        TcTerm reverse[] = {tc_symbol(terms, "symmetry", 8), search->nodes[node.parent].value, node.edge};
        path[j++] = tc_expression(terms, reverse, 3);
    }
    TcTerm witness = tc_expression(terms, path, (uint32_t)count);
    free(path);
    return witness;
}

static bool join_paths(const ProofSearch *search, TcGoal goal, size_t last, ProofJoin *join) {
    if (!goal.target) return false;
    ProofNode node = search->nodes[last];
    ProofPhase finish = goal.step ? AFTER_REWRITE : BEFORE_REWRITE;
    if (node.phase == finish && node.value == goal.target) {
        *join = (ProofJoin){last, SIZE_MAX};
        return true;
    }
    if (node.phase != finish && node.phase != FROM_TARGET) return false;
    ProofPhase opposite = node.phase == FROM_TARGET ? finish : FROM_TARGET;
    if (!(search->seen[node.value] & opposite)) return false;
    for (size_t i = 0; i < last; ++i) {
        if (search->nodes[i].value != node.value || search->nodes[i].phase != opposite) continue;
        *join = node.phase == FROM_TARGET ? (ProofJoin){i, last} : (ProofJoin){last, i};
        return true;
    }
    return false;
}

static TcDecision read_firings(TcTerms *terms, const TcPremiseTable *table, ProofSearch *search,
                                size_t at, TcEdgeRelation relation, TcGoal goal, TcOpenScope scope,
                                bool witness, ProofJoin *join) {
    size_t request = search->nodes[at].request[relation];
    if (request == SIZE_MAX) return TC_DECIDED_DECLINED;
    ProofPhase phase = relation == TC_STEP_EDGE ? AFTER_REWRITE : search->nodes[at].phase;
    TcTerm sort = phase == BEFORE_REWRITE ? goal.sort : goal.target_sort;
    size_t count = tc_premise_answer_count(table, request);
    for (size_t i = search->nodes[at].consumed[relation]; i < count; ++i) {
        TcPremiseAnswer answer = tc_premise_answer(terms, table, request, i, scope);
        if (!answer.statement) return TC_DECIDED_NO_MEMORY;
        if (answer.sort != sort) continue;
        if (answer.output < search->seen_count && (search->seen[answer.output] & phase)) continue;
        TcTerm edge = 0;
        if (witness) {
            TcTerm claim;
            TcDecision status = tc_open_premise_proof(terms, answer.proof, scope, &claim);
            if (status != TC_DECIDED_ADMITTED) return status;
            edge = tc_item(terms, tc_item(terms, claim, 4), 1);
        }
        if ((witness && !edge) || !discover(search, answer.output, phase, at, edge)) return TC_DECIDED_NO_MEMORY;
        if (join_paths(search, goal, search->count - 1, join)) return TC_DECIDED_ADMITTED;
    }
    search->nodes[at].consumed[relation] = count;
    return TC_DECIDED_DECLINED;
}

/* A reached term asks for equations at its sort and, before the one proper
 * step, for rewrites. Retain the frontier for a caller that can yield. */
static TcPremiseRound search_round(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                    TcGoal goal, TcOpenScope scope, ProofSearch *search, TcPremiseTable *table,
                                    bool witness, ProofJoin *join, uint64_t *remaining) {
    size_t visible = search->count;
    while (search->asked < visible) {
        ProofNode *node = &search->nodes[search->asked++];
        size_t count;
        TcTerm sort = node->phase == BEFORE_REWRITE ? goal.sort : goal.target_sort;
        if (goal.step && node->phase == BEFORE_REWRITE &&
            tc_premise_request(terms, table, sort, node->value, scope, TC_STEP_EDGE,
                               &node->request[TC_STEP_EDGE], &count) != TC_STORE_READY)
            return (TcPremiseRound){.status = TC_DECIDED_NO_MEMORY};
        if (program->equations &&
            tc_premise_request(terms, table, sort, node->value, scope, TC_EQUATION_EDGE,
                               &node->request[TC_EQUATION_EDGE], &count) != TC_STORE_READY)
            return (TcPremiseRound){.status = TC_DECIDED_NO_MEMORY};
    }
    TcPremiseRound round = tc_premise_round(terms, program, how, table, witness, NULL, remaining);
    if (round.status != TC_DECIDED_ADMITTED && round.status != TC_DECIDED_INTERRUPTED) return round;
    for (size_t at = 0; at < visible; ++at) {
        for (TcEdgeRelation relation = TC_STEP_EDGE; relation < TC_EDGE_RELATIONS; ++relation) {
            TcDecision found = read_firings(terms, table, search, at, relation, goal, scope, witness, join);
            if (found != TC_DECIDED_DECLINED) return (TcPremiseRound){.status = found};
        }
    }
    round.ready |= search->count > visible;
    if (round.status == TC_DECIDED_ADMITTED && !round.ready)
        round.status = round.pending ? TC_DECIDED_INTERRUPTED : goal.target ? TC_DECIDED_DECLINED : TC_DECIDED_ADMITTED;
    return round;
}

static TcPremiseRound seed_frontier(const ProgramView *program, TcGoal goal, ProofSearch *search, ProofJoin *join) {
    *join = (ProofJoin){SIZE_MAX, SIZE_MAX};
    if (!discover(search, goal.source, BEFORE_REWRITE, SIZE_MAX, 0))
        return (TcPremiseRound){.status = TC_DECIDED_NO_MEMORY};
    if (!goal.step && goal.source == goal.target) {
        *join = (ProofJoin){0, SIZE_MAX};
        return (TcPremiseRound){.status = TC_DECIDED_ADMITTED};
    }
    if (!goal.step && !program->equations)
        return (TcPremiseRound){.status = goal.target ? TC_DECIDED_DECLINED : TC_DECIDED_ADMITTED};
    if (program->equations && goal.target && !discover(search, goal.target, FROM_TARGET, SIZE_MAX, 0))
        return (TcPremiseRound){.status = TC_DECIDED_NO_MEMORY};
    return (TcPremiseRound){.status = TC_DECIDED_ADMITTED, .ready = true};
}

static TcDecision search_frontier(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                   TcGoal goal, TcOpenScope scope, ProofSearch *search,
                                   ProofJoin *join, uint64_t *remaining) {
    TcPremiseRound round = seed_frontier(program, goal, search, join);
    if (!round.ready) return round.status;
    TcPremiseTable *table = tc_premise_table_new(program);
    if (!table) return TC_DECIDED_NO_MEMORY;
    do {
        round = search_round(terms, program, how, goal, scope, search, table, goal.step || goal.target, join, remaining);
    } while (round.status == TC_DECIDED_ADMITTED && round.ready);
    tc_premise_table_free(table);
    return round.status;
}

static TcDecision form_goal(TcTerms *terms, const ProgramView *program, TcGoal *goal,
                            TcOpenScope scope, uint64_t *remaining) {
    if (!goal->target_sort) goal->target_sort = goal->sort;
    if (!goal->step && goal->target_sort != goal->sort) return TC_DECIDED_DECLINED;
    TcDecision status = normal_formed(terms, program, &goal->source, goal->sort, scope, remaining);
    if (status != TC_DECIDED_ADMITTED || !goal->target) return status;
    return normal_formed(terms, program, &goal->target, goal->target_sort, scope, remaining);
}

static TcTerm close_claim(TcTerms *terms, TcGoal goal, TcOpenScope scope, TcTerm witness) {
    const char *separator = goal.step ? "~>" : "=";
    TcTerm fields[] = {tc_symbol(terms, "prove", 5), tc_encode_endpoint_sorts(terms, goal.sort, goal.target_sort),
                       goal.source, tc_symbol(terms, separator, strlen(separator)), goal.target, witness};
    TcTerm written = tc_expression(terms, fields, 6);
    return written ? tc_close_premise_scope(terms, written, scope) : 0;
}

/* Carry the caller's names through a closed telescope. Search and replay
 * open it with their own rigid names. */
static TcDecision reopen_goal(TcTerms *terms, TcGoal *goal, TcOpenScope caller, TcSortEntry **opened) {
    *opened = NULL;
    if (!caller.count) return TC_DECIDED_ADMITTED;
    bool targeted = goal->target != 0;
    TcTerm fields[] = {tc_symbol(terms, "arguments", 9), goal->source, goal->target};
    TcTerm pair = tc_expression(terms, fields, targeted ? 3 : 2);
    TcTerm closed = pair ? tc_close_premise_scope(terms, pair, caller) : 0;
    if (!closed) return TC_DECIDED_NO_MEMORY;
    size_t count;
    TcDecision status = tc_fresh_proof_scope(terms, closed, opened, &count);
    if (status == TC_DECIDED_ADMITTED)
        status = tc_open_premise_proof(terms, closed, (TcOpenScope){*opened, count}, &pair);
    if (status == TC_DECIDED_ADMITTED) {
        goal->source = tc_item(terms, pair, 1);
        if (targeted) goal->target = tc_item(terms, pair, 2);
    }
    return status;
}

struct TcProofCursor {
    TcTerms *terms;
    ProgramView program;
    const TcInterpretation *how;
    TcGoal written, goal;
    size_t names;
    TcSortEntry *opened, *caller;
    ProofSearch search;
    ProofJoin join;
    TcPremiseTable *table;
    size_t returned;
    bool ready;
    TcDecision status;
};

void tc_proof_cursor_free(TcProofCursor *cursor) {
    if (!cursor) return;
    tc_premise_table_free(cursor->table);
    proof_free(&cursor->search);
    free(cursor->caller);
    free(cursor->opened);
    free(cursor);
}

TcDecision tc_proof_cursor_open(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                TcGoal goal, TcOpenScope caller, uint64_t *remaining, TcProofCursor **result) {
    *result = NULL;
    if (!goal.source || caller.count > SIZE_MAX / sizeof(TcSortEntry)) return TC_DECIDED_DECLINED;
    TcProofCursor *cursor = calloc(1, sizeof(*cursor));
    if (!cursor) return TC_DECIDED_NO_MEMORY;
    cursor->terms = terms;
    cursor->program = *program;
    cursor->program.cancellation = (TcCancellation){0};
    cursor->how = how;
    cursor->names = caller.count;
    TcDecision status = reopen_goal(terms, &goal, caller, &cursor->opened);
    cursor->written = goal;
    TcOpenScope scope = {cursor->opened, cursor->names};
    if (status == TC_DECIDED_ADMITTED) status = form_goal(terms, &cursor->program, &goal, scope, remaining);
    if (status == TC_DECIDED_ADMITTED && caller.count) {
        cursor->caller = malloc(caller.count * sizeof(*cursor->caller));
        if (cursor->caller) memcpy(cursor->caller, caller.name, caller.count * sizeof(*cursor->caller));
        else status = TC_DECIDED_NO_MEMORY;
    }
    if (status == TC_DECIDED_ADMITTED) {
        TcPremiseRound seed = seed_frontier(program, goal, &cursor->search, &cursor->join);
        status = seed.status;
        cursor->ready = seed.ready;
        if (seed.ready) {
            cursor->table = tc_premise_table_new(&cursor->program);
            if (!cursor->table) status = TC_DECIDED_NO_MEMORY;
        }
    }
    if (status != TC_DECIDED_ADMITTED) {
        tc_proof_cursor_free(cursor);
        return status;
    }
    cursor->goal = goal;
    cursor->written.target_sort = goal.target_sort;
    *result = cursor;
    return TC_DECIDED_ADMITTED;
}

static ProofJoin next_result(TcProofCursor *cursor) {
    if (cursor->goal.target && !cursor->returned && cursor->join.source != SIZE_MAX) {
        cursor->returned = 1;
        return cursor->join;
    }
    ProofPhase finish = cursor->goal.step ? AFTER_REWRITE : BEFORE_REWRITE;
    while (!cursor->goal.target && cursor->returned < cursor->search.count) {
        size_t at = cursor->returned++;
        if (cursor->search.nodes[at].phase == finish) return (ProofJoin){at, SIZE_MAX};
    }
    return (ProofJoin){SIZE_MAX, SIZE_MAX};
}

TcProofAnswer tc_proof_cursor_next(TcProofCursor *cursor, uint64_t *remaining) {
    TcTerms *terms = cursor->terms;
    TcOpenScope scope = {cursor->opened, cursor->names};
    ProofJoin join = next_result(cursor);
    if (join.source == SIZE_MAX && cursor->ready && *remaining) {
        TcPremiseRound round = search_round(terms, &cursor->program, cursor->how, cursor->goal, scope,
                                            &cursor->search, cursor->table, true, &cursor->join, remaining);
        cursor->status = round.status;
        cursor->ready = round.status == TC_DECIDED_ADMITTED ? round.ready :
                        round.status == TC_DECIDED_INTERRUPTED && !*remaining;
        join = next_result(cursor);
    }
    if (join.source == SIZE_MAX)
        return (TcProofAnswer){.status = cursor->ready && !*remaining ? TC_DECIDED_INTERRUPTED : cursor->status,
                               .more = cursor->ready};
    TcGoal goal = cursor->written;
    if (!goal.target) goal.target = cursor->search.nodes[join.source].value;
    TcTerm witness = build_witness(terms, &cursor->search, join);
    TcTerm claim = close_claim(terms, goal, scope, witness);
    if (!claim) return (TcProofAnswer){.status = TC_DECIDED_NO_MEMORY};
    TcTerm value = goal.target;
    if (scope.count) {
        TcTerm closed = tc_close_premise_scope(terms, value, scope);
        if (!closed) return (TcProofAnswer){.status = TC_DECIDED_NO_MEMORY};
        TcDecision status = tc_open_premise_proof(terms, closed, (TcOpenScope){cursor->caller, scope.count}, &value);
        if (status != TC_DECIDED_ADMITTED) return (TcProofAnswer){.status = status};
    }
    return (TcProofAnswer){.status = TC_DECIDED_ADMITTED, .more = !cursor->goal.target,
                           .value = value, .claim = claim};
}

static TcDecision find_proof(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                             TcGoal goal, uint64_t *remaining, TcTerm *claim) {
    TcProofCursor *cursor;
    TcDecision status = tc_proof_cursor_open(terms, program, how, goal, (TcOpenScope){0}, remaining, &cursor);
    if (status != TC_DECIDED_ADMITTED) return status;
    TcProofAnswer answer;
    do { answer = tc_proof_cursor_next(cursor, remaining); } while (!answer.claim && answer.more && *remaining);
    tc_proof_cursor_free(cursor);
    *claim = answer.claim;
    return !answer.claim && answer.status == TC_DECIDED_ADMITTED ? TC_DECIDED_DECLINED : answer.status;
}

static TcDecision write_successors(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                    TcGoal goal, uint64_t *remaining, FILE *out) {
    TcProofCursor *cursor;
    TcDecision status = tc_proof_cursor_open(terms, program, how, goal, (TcOpenScope){0}, remaining, &cursor);
    if (status != TC_DECIDED_ADMITTED) return status;
    for (;;) {
        TcProofAnswer answer = tc_proof_cursor_next(cursor, remaining);
        status = answer.status;
        if (answer.value) {
            fputs("(successor ", out);
            tc_print(terms, answer.value, out);
            fputc(' ', out);
            tc_print(terms, tc_item(terms, answer.claim, 5), out);
            if (fputs(")\n", out) == EOF || ferror(out)) { status = TC_DECIDED_HOST_ERROR; break; }
        } else if (!answer.more || !*remaining) break;
    }
    tc_proof_cursor_free(cursor);
    return status;
}

TcDecision tc_check_proof_claim(TcTerms *terms, const ProgramView *presentation, const TcInterpretation *how,
                                TcTerm claim, uint64_t *remaining, TcTerm *reading) {
    TcSortEntry *opened;
    size_t count;
    TcDecision status = tc_fresh_proof_scope(terms, claim, &opened, &count);
    if (status != TC_DECIDED_ADMITTED) return status;
    TcOpenScope scope = {opened, count};
    TcTerm written;
    status = tc_open_premise_proof(terms, claim, scope, &written);
    if (status == TC_DECIDED_ADMITTED && (!tc_form_head(terms, written, "prove") || tc_length(terms, written) != 6))
        status = TC_DECIDED_DECLINED;
    if (status == TC_DECIDED_ADMITTED) {
        TcTerm op = tc_item(terms, written, 3);
        TcGoal goal = {.source = tc_item(terms, written, 2), .target = tc_item(terms, written, 4),
                       .step = word(terms, op, "~>"), .witness = tc_item(terms, written, 5)};
        if ((!goal.step && !word(terms, op, "=")) ||
            !tc_decode_endpoint_sorts(terms, tc_item(terms, written, 1), &goal.sort, &goal.target_sort))
            status = TC_DECIDED_DECLINED;
        else {
            ProgramView program = *presentation;
            program.cancellation = (TcCancellation){0};
            status = form_goal(terms, &program, &goal, scope, remaining);
            if (status == TC_DECIDED_ADMITTED) {
                TcTerm witness;
                status = replay_with_premises(terms, &program, how, goal, scope, remaining, reading ? &witness : NULL);
                if (status == TC_DECIDED_ADMITTED && reading) {
                    *reading = close_claim(terms, goal, scope, witness);
                    if (!*reading) status = TC_DECIDED_NO_MEMORY;
                }
            }
        }
    }
    free(opened);
    return status;
}

TcDecision tc_prove_in_view(TcTerms *terms, const ProgramView *presentation, const TcInterpretation *how,
                            TcGoal goal, uint64_t *remaining, FILE *out) {
    TcOpenScope scope = {0};
    if (goal.target && !goal.witness && !goal.readback) {
        TcTerm claim;
        TcDecision status = find_proof(terms, presentation, how, goal, remaining, &claim);
        if (status != TC_DECIDED_ADMITTED) return status;
        tc_print(terms, tc_item(terms, claim, 5), out);
        return fputc('\n', out) == EOF || ferror(out) ? TC_DECIDED_HOST_ERROR : TC_DECIDED_ADMITTED;
    }
    if (goal.step && !goal.target && !goal.readback && !goal.witness)
        return write_successors(terms, presentation, how, goal, remaining, out);
    /* A proof names its equation instances even when the ordinary explorer
     * can use a normal form for a particular equational presentation. */
    ProgramView program = *presentation;
    program.cancellation = (TcCancellation){0};
    if (goal.readback && (!goal.witness || !goal.target)) return TC_DECIDED_DECLINED;
    TcDecision status = form_goal(terms, &program, &goal, scope, remaining);
    if (status != TC_DECIDED_ADMITTED) return status;
    if (!goal.step && !goal.target) {
        if (goal.witness) return TC_DECIDED_DECLINED;
        fputs("(canonical-value ", out);
        tc_print(terms, goal.source, out);
        fputs(")\n", out);
        return ferror(out) ? TC_DECIDED_HOST_ERROR : TC_DECIDED_ADMITTED;
    }
    if (goal.target) {
        TcTerm witness;
        status = replay_with_premises(terms, &program, how, goal, scope, remaining, goal.readback ? &witness : NULL);
        if (status == TC_DECIDED_ADMITTED && goal.readback) {
            fputs("(proof-reading ", out);
            tc_print(terms, goal.source, out);
            fputc(' ', out);
            tc_print(terms, goal.target, out);
            fputc(' ', out);
            tc_print(terms, witness, out);
            fputs(")\n", out);
            if (ferror(out)) status = TC_DECIDED_HOST_ERROR;
        }
        return status;
    }
    return TC_DECIDED_DECLINED;
}

static TcDecision equation_class(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                 TcTerm source, TcTerm sort, ProofSearch *search, uint64_t *remaining) {
    TcDecision status = normal_formed(terms, program, &source, sort, (TcOpenScope){0}, remaining);
    if (status != TC_DECIDED_ADMITTED) return status;
    ProofJoin join = {SIZE_MAX, SIZE_MAX};
    TcGoal goal = {.sort = sort, .source = source};
    return search_frontier(terms, program, how, goal, (TcOpenScope){0}, search, &join, remaining);
}

static TcDecision equiv_representative_at(TcTerms *terms, const ProgramView *program,
                                           const TcInterpretation *how, TcTerm source, TcTerm sort,
                                           TcTerm *value, uint64_t *remaining) {
    *value = 0;
    ProofSearch search = {0};
    TcDecision status = equation_class(terms, program, how, source, sort, &search, remaining);
    if (status == TC_DECIDED_ADMITTED) {
        *value = search.nodes[0].value;
        for (size_t i = 1; i < search.count; ++i)
            if (tc_term_order(terms, search.nodes[i].value, *value) < 0) *value = search.nodes[i].value;
    }
    proof_free(&search);
    return status;
}

TcDecision tc_equiv_representative(TcTerms *terms, const ProgramView *program,
                                    const TcInterpretation *how, TcTerm source, TcTerm *value,
                                    uint64_t *remaining) {
    TcTerm sort = tc_formation_sort(terms, program, source, NULL, 0);
    return equiv_representative_at(terms, program, how, source, sort, value, remaining);
}

/* Ordinary exploration observes a representative of each complete class.
 * It must finish the entry class to decide whether an atom can step. */
TcContextMoves *tc_modulo_moves(TcTerms *terms, const ProgramView *program,
                                const TcInterpretation *how, TcTerm source, uint64_t *remaining) {
    TcTerm sort = tc_formation_sort(terms, program, source, NULL, 0);
    ProofSearch entry = {0}, successors = {0};
    TcDecision status = equation_class(terms, program, how, source, sort, &entry, remaining);
    for (size_t i = 0; status == TC_DECIDED_ADMITTED && i < entry.count; ++i) {
        TcContextMoves *moves = tc_labeled_moves(terms, program, how, entry.nodes[i].value, sort,
                                                 false, false, remaining);
        if (!moves) { status = TC_DECIDED_NO_MEMORY; break; }
        status = moves->status;
        if (status == TC_DECIDED_DECLINED) status = TC_DECIDED_ADMITTED;
        for (size_t j = 0; status == TC_DECIDED_ADMITTED && j < moves->count; ++j) {
            TcContextMove move = moves->move[j];
            TcTerm result_sort = move.sort ? move.sort : tc_formation_sort(terms, program, move.value, NULL, 0);
            TcTerm value;
            status = equiv_representative_at(terms, program, how, move.value, result_sort, &value, remaining);
            if (status == TC_DECIDED_ADMITTED && !discover(&successors, value, BEFORE_REWRITE, SIZE_MAX, 0))
                status = TC_DECIDED_NO_MEMORY;
        }
        tc_contextual_free(moves);
    }
    size_t count = successors.count;
    TcContextMoves *answer = NULL;
    if (count <= (SIZE_MAX - sizeof(*answer)) / sizeof(*answer->move))
        answer = calloc(1, sizeof(*answer) + count * sizeof(*answer->move));
    if (answer) {
        answer->status = status;
        answer->count = answer->capacity = count;
        for (size_t i = 0; i < count; ++i) answer->move[i].value = successors.nodes[i].value;
    }
    proof_free(&successors);
    proof_free(&entry);
    return answer;
}
