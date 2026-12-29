#include "tcalc_binder.h"
#include "tcalc_cursor.h"
#include "tcalc_context.h"
#include "tcalc_collection.h"
#include "tcalc_derivation.h"
#include "tcalc_digits.h"
#include "tcalc_formation.h"
#include "tcalc_lists.generated.h"
#include "tcalc_scoped.h"
#include "tcalc_term_memo.h"

#include <stdlib.h>
#include <string.h>

typedef enum {
    BEFORE_REWRITE = 1,
    AFTER_REWRITE = 2,
    FROM_TARGET = 4
} ProofPhase;

typedef struct {
    TcTerm sort, value, edge;
    size_t parent, rewrites, conversions;
    uint32_t height, spelling;
    size_t request[TC_EDGE_RELATIONS], consumed[TC_EDGE_RELATIONS];
    ProofPhase phase;
    bool contraction, supplied;
    bool replied; /* found after a reply to a question about a judgment */
} ProofNode;

typedef struct {
    ProofNode *nodes;
    size_t count, capacity, asked, assumed;
    uint32_t premise;
    TcTermMemo first[FROM_TARGET + 1]; /* by phase: the first node with a value, by its number from one */
    bool typed, pending, outside;
    size_t rank;
    TcTerm requested;
    TcTermMemo omitted;
} ProofSearch;

typedef struct {
    size_t source, target;
} ProofJoin;

static TcDecision normal_presentation(TcTerms *terms, const ProgramView *program, TcTerm *value,
                                      TcTerm sort, TcOpenScope scope, TcSpelling *spelling, uint64_t *remaining) {
    TcTerm written = *value;
    bool reduces;
    TcDecision status = tc_endpoint_formation(terms, program, written, sort, scope, &reduces, remaining);
    if (status != TC_DECIDED_ADMITTED) return status;
    TcTerm input = written;
    if (reduces) {
        uint32_t total = 0;
        TcScopedVerdict normalized = tc_scoped_request(terms, TC_SCOPED_NORMALIZE, written, 0,
                                                       0, &input, &total, remaining);
        if (normalized == TC_SCOPED_NO_MEMORY) return TC_DECIDED_NO_MEMORY;
        if (normalized == TC_SCOPED_REFUSED) return TC_DECIDED_DECLINED;
        if (normalized != TC_SCOPED_ADMITTED) return TC_DECIDED_INTERRUPTED;
        if (spelling && *spelling) {
            TcDisplayBindings names = {0};
            *spelling = tc_display_instance(terms, &names, written, *spelling, input);
        }
    }
    status = tc_normalize_presented(terms, input, false, program, value, spelling, remaining);
    if (status != TC_DECIDED_ADMITTED || *value == written) return status;
    if (!sort) sort = tc_formation_sort(terms, program, *value, scope.name, scope.count, remaining);
    return tc_formed_in(terms, program, *value, sort, scope, remaining);
}

static TcDecision normal_formed(TcTerms *terms, const ProgramView *program, TcTerm *value,
                                 TcTerm sort, TcOpenScope scope, uint64_t *remaining) {
    return normal_presentation(terms, program, value, sort, scope, NULL, remaining);
}

static bool symmetric_edge(const TcTerms *terms, TcTerm edge) {
    return tc_form_head(terms, edge, "symmetry") && tc_length(terms, edge) == 3;
}

/* Opening a transition assumption is shared by search and checking.
 * Its ordinal selects an occurrence. It can supply only the declared
 * endpoints in their own scope, even under schematic substitution. */
static TcDecision assumed_transition(TcTerms *terms, const ProgramView *program,
                                     TcTerm statement, TcOpenScope scope,
                                     TcTerm source, TcTerm sort, bool path,
                                     TcGoal *result, uint64_t *remaining) {
    if (!statement) return TC_DECIDED_DECLINED;
    if (tc_form_head(terms, statement, "scope")) {
        TcDecision status = tc_open_premise_proof(terms, statement, scope, &statement);
        if (status != TC_DECIDED_ADMITTED) return status;
    }
    TcPremiseRelation relation;
    TcTerm from, to;
    if (!tc_transition_premise(terms, statement, &relation) ||
        (relation == TC_REACHABILITY && !path) ||
        !tc_decode_endpoint_sorts(terms, tc_item(terms, statement, 1), &from, &to) ||
        !tc_same_sort(terms, from, sort)) return TC_DECIDED_DECLINED;
    TcGoal step = {.source = tc_item(terms, statement, 2), .sort = from,
                   .target = tc_item(terms, statement, 3), .target_sort = to,
                   .step = true, .path = relation == TC_REACHABILITY};
    TcDecision status = normal_formed(terms, program, &step.source, from, scope, remaining);
    if (status != TC_DECIDED_ADMITTED) return status;
    if (step.source != source) return TC_DECIDED_DECLINED;
    status = normal_formed(terms, program, &step.target, to, scope, remaining);
    if (status == TC_DECIDED_ADMITTED) *result = step;
    return status;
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
        if (goal.step && !stepped && tc_form_head(terms, edge, "hypothesis")) {
            TcGoal used;
            TcDecision status = assumed_transition(terms, program, tc_proof_assumption(terms, program, edge),
                                                    scope, current, source_sort, false, &used, remaining);
            if (status != TC_DECIDED_ADMITTED) return status;
            if (!tc_same_sort(terms, used.target_sort, goal.target_sort)) return TC_DECIDED_DECLINED;
            if (edges) edges[i] = edge;
            current = used.target;
            stepped = true;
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
        if (tc_symbol_is(terms, action, "forward")) direction = TC_FORWARD;
        else if (tc_symbol_is(terms, action, "reverse")) direction = TC_REVERSE;
        else if (tc_symbol_is(terms, action, "rewrite") && goal.step && !stepped && !inverse) {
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
        TcTerm choices = 0;
        if (end > first && tc_form_head(terms, tc_item(terms, address, end - 1), "choose"))
            choices = tc_item(terms, address, --end);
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
                                    path, depth, cut, choices, premises, scope, read, representative != 0, goal.places,
                                    edges ? &edges[i] : NULL, remaining);
        if (path != local) free(path);
        if (status != TC_DECIDED_ADMITTED) return status;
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
    TcTerm reached, reached_sort;
    TcTerm *segments;
    uint32_t edge, premise;
    TcOpenScope scope;
    TcSortEntry *opened;
    TcInternalPolicy internal;
    bool segment, changed_endpoints;
} ReplayFrame;

static TcDecision open_proof_application(TcTerms *terms, TcTerm *witness, uint64_t *remaining);

static TcDecision replay_begin(TcTerms *terms, ReplayFrame *frame, TcGoal goal,
                               TcOpenScope scope, bool reading, uint64_t *remaining) {
    TcDecision status = open_proof_application(terms, &goal.witness, remaining);
    if (status != TC_DECIDED_ADMITTED) return status;
    frame->goal = goal;
    frame->scope = scope;
    frame->edge = frame->premise = 1;
    if (!goal.path) return TC_DECIDED_ADMITTED;
    if (!tc_form_head(terms, goal.witness, "witness")) return TC_DECIDED_DECLINED;
    frame->reached = goal.source;
    frame->reached_sort = goal.sort;
    if (reading) {
        frame->segments = calloc(tc_length(terms, goal.witness), sizeof(*frame->segments));
        if (!frame->segments) return TC_DECIDED_NO_MEMORY;
        frame->segments[0] = tc_item(terms, goal.witness, 0);
    }
    return TC_DECIDED_ADMITTED;
}

static TcDecision replay_frame(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                const ReplayFrame *frame, const TcProofRead *read, TcTerm *result,
                                uint64_t *remaining) {
    TcGoal goal = frame->goal;
    uint32_t count = tc_length(terms, goal.witness);
    if (goal.path) {
        if (frame->reached != goal.target || frame->reached_sort != goal.target_sort)
            return TC_DECIDED_DECLINED;
        if (read->citation) *result = tc_expression(terms, frame->segments, count);
        return read->citation && !*result ? TC_DECIDED_NO_MEMORY : TC_DECIDED_ADMITTED;
    }
    TcTerm *edges = read->citation && count ? calloc(count, sizeof(*edges)) : NULL;
    if (read->citation && count && !edges) return TC_DECIDED_NO_MEMORY;
    TcDecision status = replay_proof(terms, program, how, goal, frame->scope, read, edges, remaining);
    if (status == TC_DECIDED_ADMITTED && edges) {
        edges[0] = tc_item(terms, goal.witness, 0);
        *result = tc_expression(terms, edges, count);
        if (!*result) status = TC_DECIDED_NO_MEMORY;
    }
    free(edges);
    return status;
}

static TcDecision replay_child(TcTerms *terms, const ProgramView *program, const TcInterpretation *how, TcTerm proof,
                                ReplayFrame *frame, bool reading, uint64_t *remaining) {
    size_t openings;
    TcDecision status = tc_fresh_proof_scope(terms, proof, &frame->opened, &openings);
    if (status != TC_DECIDED_ADMITTED) return status;
    TcOpenScope scope = {frame->opened, openings};
    TcTerm claim;
    status = tc_open_premise_proof(terms, proof, scope, &claim);
    if (status != TC_DECIDED_ADMITTED) return status;
    frame->claim = proof;
    TcGoal goal;
    if (tc_form_head(terms, claim, "step") && tc_length(terms, claim) == 5) {
        /* Literal premises cite one rewrite. The equational reading
         * admits the surrounding conversions checked by replay_proof. */
        TcTerm path = tc_item(terms, claim, 4);
        status = open_proof_application(terms, &path, remaining);
        if (status != TC_DECIDED_ADMITTED) return status;
        if (how->internal != TC_INTERNAL_EQUATIONAL &&
            (!tc_form_head(terms, path, "witness") || tc_length(terms, path) != 2 ||
             !tc_form_head(terms, tc_item(terms, path, 1), "rewrite"))) return TC_DECIDED_DECLINED;
        goal = (TcGoal){.source = tc_item(terms, claim, 2), .target = tc_item(terms, claim, 3),
                         .step = true, .witness = path};
        if (!tc_decode_endpoint_sorts(terms, tc_item(terms, claim, 1), &goal.sort, &goal.target_sort))
            return TC_DECIDED_DECLINED;
    } else if (!tc_decode_proof_goal(terms, claim, &goal) ||
               (!goal.path && (goal.step || how->internal != TC_INTERNAL_EQUATIONAL))) {
        return TC_DECIDED_DECLINED;
    }
    TcTerm source = goal.source, target = goal.target;
    status = tc_form_goal(terms, program, &goal, scope, remaining);
    frame->changed_endpoints = goal.source != source || goal.target != target;
    return status == TC_DECIDED_ADMITTED ? replay_begin(terms, frame, goal, scope, reading, remaining) : status;
}

static ReplayFrame *replay_push(ReplayFrame **stack, size_t *count, size_t *capacity) {
    if (*count == *capacity) {
        if (*capacity > SIZE_MAX / 2 / sizeof(**stack)) return NULL;
        size_t next = 2 * *capacity;
        ReplayFrame *grown = realloc(*stack, next * sizeof(**stack));
        if (!grown) return NULL;
        *stack = grown;
        *capacity = next;
    }
    ReplayFrame *frame = &(*stack)[(*count)++];
    *frame = (ReplayFrame){0};
    return frame;
}

typedef struct {
    TcTerm *items;
    size_t count, capacity;
} ProofCitations;

/* The postorder reading can name a verified child. Each use retains its
 * own position, while collection and freshness readings stay at the use. */
static TcTerm cite_reading(TcTerms *terms, ProofCitations *citations, TcTerm claim) {
    if (!citations || !claim) return claim;
    if (citations->count == UINT32_MAX) return 0;
    if (citations->count == citations->capacity || !citations->items) {
        if (citations->capacity > SIZE_MAX / 2 / sizeof(*citations->items)) return 0;
        size_t capacity = citations->capacity ? 2 * citations->capacity : 8;
        TcTerm *items = realloc(citations->items, capacity * sizeof(*items));
        if (!items) return 0;
        citations->items = items;
        citations->capacity = capacity;
    }
    TcTerm ref[] = {tc_symbol(terms, "proof-ref", 9), tc_integer(terms, citations->count - 1)};
    TcTerm use = tc_expression(terms, ref, 2);
    if (use) citations->items[citations->count++] = claim;
    return use;
}

/* A parent matches the endpoints actually established by replay.
 * In particular, reordering a written bag cannot redirect a caller's
 * choice of member. Reuse the normalized child across all its uses. */
static TcTerm closed_child(TcTerms *terms, const ReplayFrame *frame, TcTerm witness) {
    TcGoal step = frame->goal;
    if (step.path || !step.step) return tc_close_proof_claim(terms, step, frame->scope, witness);
    TcTerm fields[] = {tc_symbol(terms, "step", 4), tc_encode_endpoint_sorts(terms, step.sort, step.target_sort),
                       step.source, step.target, witness};
    TcTerm claim = tc_expression(terms, fields, 5);
    return claim ? tc_close_premise_scope(terms, claim, frame->scope) : 0;
}

/* Check each child's claim before the caller can consume its conclusion.
 * The term arena shares repeated children. Their uses remain ordered. */
static TcDecision replay_goal(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                              TcGoal goal, TcOpenScope scope, uint64_t *remaining, TcTerm *reading,
                              ProofCitations *citations) {
    size_t capacity = 8, count = 1, nodes = terms->nodes, judgments = 0;
    ReplayFrame *stack = malloc(capacity * sizeof(*stack));
    /* A child of a law can use conversions that the same child of a
     * literal rewrite cannot use. Remember each reading separately. */
    uint8_t *checked = calloc(nodes, sizeof(*checked));
    TcTermMemo normalized = {0};
    TcProofRead read = {.citation = reading ? calloc(nodes, sizeof(*read.citation)) : NULL,
                        .count = nodes, .normalized = &normalized};
    if (!stack || !checked || (reading && !read.citation)) {
        free(read.citation);
        free(stack);
        free(checked);
        return TC_DECIDED_NO_MEMORY;
    }
    TcTerm witness = 0;
    stack[0] = (ReplayFrame){.internal = how->internal};
    TcDecision status = replay_begin(terms, &stack[0], goal, scope, reading != NULL, remaining);
    while (count && status == TC_DECIDED_ADMITTED) {
        ReplayFrame *frame = &stack[count - 1];
        TcInterpretation local = *how;
        local.internal = frame->internal;
        TcTerm premises;
        if (frame->each) {
            premises = frame->each;
            if (frame->premise >= tc_length(terms, premises)) {
                checked[frame->claim] |= (uint8_t)(1u << frame->internal);
                --count;
                continue;
            }
        } else if (frame->edge >= tc_length(terms, frame->goal.witness)) {
            TcTerm expanded = 0;
            status = replay_frame(terms, program, &local, frame, &read, &expanded, remaining);
            if (status == TC_DECIDED_ADMITTED) {
                if (frame->claim) {
                    checked[frame->claim] |= (uint8_t)(1u << frame->internal);
                    TcTerm body = 0;
                    if (read.citation || frame->changed_endpoints) {
                        body = closed_child(terms, frame, read.citation ? expanded : frame->goal.witness);
                        if (!body) { status = TC_DECIDED_NO_MEMORY; break; }
                    }
                    if (frame->changed_endpoints) {
                        tc_memo_put(&normalized, frame->claim, body);
                        if (tc_memo_get(&normalized, frame->claim) != body) {
                            status = TC_DECIDED_NO_MEMORY;
                            break;
                        }
                    }
                    if (read.citation) {
                        TcTerm child = cite_reading(terms, citations, body);
                        if (!child) status = TC_DECIDED_NO_MEMORY;
                        else read.citation[frame->claim] = child;
                    }
                } else if (frame->segment) {
                    if (reading) {
                        ReplayFrame *parent = &stack[count - 2];
                        TcTerm claim = tc_close_proof_claim(terms, frame->goal, (TcOpenScope){0}, expanded);
                        if (claim) parent->segments[parent->edge - 1] = claim;
                        else status = TC_DECIDED_NO_MEMORY;
                    }
                } else witness = expanded;
            }
            free(frame->opened);
            free(frame->segments);
            --count;
            continue;
        } else if (frame->goal.path) {
            if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
            --*remaining;
            TcGoal segment;
            TcTerm written = tc_item(terms, frame->goal.witness, frame->edge);
            if (tc_form_head(terms, written, "hypothesis")) {
                status = assumed_transition(terms, program, tc_proof_assumption(terms, program, written),
                                             frame->scope, frame->reached, frame->reached_sort,
                                             true, &segment, remaining);
                if (status != TC_DECIDED_ADMITTED) break;
                /* A proper step has its own claim, including when cited
                 * inside a longer path. A path hypothesis stands alone. */
                if (!segment.path) { status = TC_DECIDED_DECLINED; break; }
                frame->reached = segment.target;
                frame->reached_sort = segment.target_sort;
                if (reading) frame->segments[frame->edge] = written;
                ++frame->edge;
                continue;
            }
            bool wrapped = tc_form_head(terms, written, "compatible") && tc_length(terms, written) == 2;
            if (wrapped) written = tc_item(terms, written, 1);
            if (!tc_decode_proof_goal(terms, written, &segment) || segment.path ||
                segment.sort != frame->reached_sort ||
                wrapped != (segment.step && frame->goal.places == TC_COMPATIBLE_PLACES)) {
                status = TC_DECIDED_DECLINED;
                break;
            }
            if (wrapped) segment.places = TC_COMPATIBLE_PLACES;
            TcOpenScope ambient = frame->scope;
            status = tc_form_goal(terms, program, &segment, ambient, remaining);
            if (status != TC_DECIDED_ADMITTED) break;
            if (segment.source != frame->reached) { status = TC_DECIDED_DECLINED; break; }
            frame->reached = segment.target;
            frame->reached_sort = segment.target_sort;
            ++frame->edge;
            ReplayFrame *child = replay_push(&stack, &count, &capacity);
            if (!child) { status = TC_DECIDED_NO_MEMORY; break; }
            child->segment = true;
            child->internal = local.internal;
            status = replay_begin(terms, child, segment, ambient, reading != NULL, remaining);
            continue;
        } else {
            TcTerm edge = tc_item(terms, frame->goal.witness, frame->edge);
            if (symmetric_edge(terms, edge)) edge = tc_item(terms, edge, 2);
            local.internal = tc_premise_policy(frame->internal, !tc_form_head(terms, edge, "rewrite"));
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
        /* Recheck the underlying proof once. The caller validates its own
         * selection against that answer at each use, including duplicates. */
        if (tc_form_head(terms, claim, "matched")) {
            if (tc_length(terms, claim) != 3 || !tc_form_head(terms, tc_item(terms, claim, 1), "choose")) {
                status = TC_DECIDED_DECLINED;
                break;
            }
            claim = tc_item(terms, claim, 2);
        }
        if (!claim || claim >= terms->nodes) {
            status = TC_DECIDED_DECLINED;
            break;
        }
        if (claim >= nodes) {
            size_t grown = terms->nodes;
            if (nodes <= SIZE_MAX / 2 && 2 * nodes > grown) grown = 2 * nodes;
            uint8_t *new_checked = realloc(checked, grown * sizeof(*checked));
            if (!new_checked) { status = TC_DECIDED_NO_MEMORY; break; }
            checked = new_checked;
            memset(checked + nodes, 0, (grown - nodes) * sizeof(*checked));
            if (read.citation) {
                if (grown > SIZE_MAX / sizeof(*read.citation)) { status = TC_DECIDED_NO_MEMORY; break; }
                TcTerm *new_citation = realloc(read.citation, grown * sizeof(*read.citation));
                if (!new_citation) { status = TC_DECIDED_NO_MEMORY; break; }
                read.citation = new_citation;
                memset(read.citation + nodes, 0, (grown - nodes) * sizeof(*read.citation));
                read.count = grown;
            }
            nodes = grown;
        }
        uint8_t reading_bit = (uint8_t)(1u << local.internal);
        if (checked[claim] & reading_bit) continue;
        if (tc_form_head(terms, claim, "fresh-proof") && tc_length(terms, claim) == 1) continue;
        if (tc_form_head(terms, claim, "inhabitant") && tc_length(terms, claim) == 2) continue;
        if (tc_form_head(terms, claim, "member-proof") && tc_length(terms, claim) == 2) continue;
        if (tc_form_head(terms, claim, "judgment")) {
            if (!tc_judgment_premise(terms, program, claim) ||
                (uint64_t)tc_value(terms, tc_item(terms, claim, 1)) != judgments + 1)
                status = TC_DECIDED_DECLINED;
            else ++judgments;
            continue;
        }
        if (tc_form_head(terms, claim, "hypothesis")) {
            if (!tc_proof_assumption(terms, program, claim)) status = TC_DECIDED_DECLINED;
            continue;
        }
        if (tc_form_head(terms, claim, "fact")) {
            status = tc_check_relation_fact(terms, program, claim, remaining);
            if (status == TC_DECIDED_ADMITTED) {
                checked[claim] |= reading_bit;
                if (citations) {
                    read.citation[claim] = cite_reading(terms, citations, claim);
                    if (!read.citation[claim]) status = TC_DECIDED_NO_MEMORY;
                }
            }
            continue;
        }
        bool member = frame->each && tc_form_head(terms, frame->each, "each-proof");
        ReplayFrame *child = replay_push(&stack, &count, &capacity);
        if (!child) { status = TC_DECIDED_NO_MEMORY; break; }
        child->internal = local.internal;
        if (local.internal == TC_INTERNAL_PRESENTED && tc_form_head(terms, claim, "listed") &&
            tc_length(terms, claim) == 3 && tc_form_head(terms, tc_item(terms, claim, 1), "positions"))
            *child = (ReplayFrame){.claim = claim, .each = claim, .premise = 2, .internal = local.internal};
        else if (tc_form_head(terms, claim, "each-proof") || (member && tc_form_head(terms, claim, "premises")) ||
            (local.internal == TC_INTERNAL_EQUATIONAL && tc_form_head(terms, claim, "presented-fact")))
            *child = (ReplayFrame){.claim = claim, .each = claim, .premise = 1, .internal = local.internal};
        else status = replay_child(terms, program, &local, claim, child, reading != NULL, remaining);
    }
    for (size_t i = 0; i < count; ++i) {
        free(stack[i].opened);
        free(stack[i].segments);
    }
    free(normalized.slots);
    free(read.citation);
    free(stack);
    free(checked);
    if (status == TC_DECIDED_ADMITTED && program->judgments && program->judgments->count != judgments)
        status = TC_DECIDED_DECLINED;
    if (status == TC_DECIDED_ADMITTED && reading) *reading = witness;
    return status;
}

static void proof_free(ProofSearch *search) {
    free(search->nodes);
    for (size_t i = 0; i < sizeof search->first / sizeof *search->first; ++i) free(search->first[i].slots);
    free(search->omitted.slots);
}

static uint64_t state_key(TcTerm sort, TcTerm value) {
    return ((uint64_t)sort << 32) | value;
}

/* A value can be reached before or after a rewrite, or by equations from
 * the requested target. Each of these visits keeps its own predecessor. */
static uint64_t node_key(const ProofSearch *search, TcTerm sort, TcTerm value) {
    return (uint64_t)value << 32 | (search->typed ? sort : 0);
}

/* The first node with this value in this phase, from one, or zero. A typed
 * search tells its sorts apart. */
static size_t proof_seen(const ProofSearch *search, TcTerm sort, TcTerm value, ProofPhase phase) {
    return tc_memo_get(&search->first[phase], node_key(search, sort, value));
}

/* Change of representative has no observable loop. Only the current
 * uninterrupted chain of equations counts here. Two incoming paths
 * to one term can cite different equations or premise witnesses. */
static bool on_conversion_path(const ProofSearch *search, size_t at, TcTerm sort, TcTerm value) {
    while (at != SIZE_MAX) {
        const ProofNode *node = &search->nodes[at];
        if (node->value == value && node->sort == sort) return true;
        if (node->contraction) break;
        at = node->parent;
    }
    return false;
}

/* A seed opens a new phase. For later nodes read_firings has already
 * tested endpoint identity or selected a distinct proof occurrence. */
static bool discover(ProofSearch *search, TcTerm sort, TcTerm value, ProofPhase phase,
                     size_t parent, TcTerm edge) {
    if (search->count == search->capacity) {
        if (search->capacity > SIZE_MAX / 2 / sizeof(*search->nodes)) return false;
        size_t capacity = search->capacity ? 2 * search->capacity : 16;
        ProofNode *grown = realloc(search->nodes, capacity * sizeof(*grown));
        if (!grown) return false;
        search->nodes = grown;
        search->capacity = capacity;
    }
    if (search->count >= UINT32_MAX || (!proof_seen(search, sort, value, phase) &&
        !tc_memo_put(&search->first[phase], node_key(search, sort, value), (TcTerm)search->count + 1))) return false;
    search->nodes[search->count++] = (ProofNode){.sort = sort, .value = value, .edge = edge, .parent = parent,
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
        path[j++] = search->nodes[i].edge;
    }
    TcTerm witness = tc_expression(terms, path, (uint32_t)count);
    free(path);
    return witness;
}

/* A single proper step has a before and an after. A path may stop at
 * the initial node or continue through any number of proper steps. */
static ProofPhase answer_phase(TcGoal goal) {
    return goal.step && !goal.path ? AFTER_REWRITE : BEFORE_REWRITE;
}

static bool join_paths(const ProofSearch *search, TcGoal goal, size_t last, ProofJoin *join) {
    if (!goal.target) return false;
    ProofNode node = search->nodes[last];
    ProofPhase finish = answer_phase(goal);
    if (node.phase == finish && node.sort == goal.target_sort && node.value == goal.target) {
        *join = (ProofJoin){last, SIZE_MAX};
        return true;
    }
    if (node.phase != finish && node.phase != FROM_TARGET) return false;
    ProofPhase opposite = node.phase == FROM_TARGET ? finish : FROM_TARGET;
    size_t i = proof_seen(search, node.sort, node.value, opposite);
    if (!i || --i >= last || search->nodes[i].sort != node.sort) return false;
    *join = node.phase == FROM_TARGET ? (ProofJoin){i, last} : (ProofJoin){last, i};
    return true;
}

/* A supplied path can be composed with earlier and later firings.
 * Its citation consumes a position in the proof, never a proper-step
 * permission. Resume the next frontier at the same premise on a cut. */
static TcDecision read_assumptions(TcTerms *terms, const ProgramView *program, ProofSearch *search,
                                    size_t visible, TcGoal goal, TcOpenScope scope, bool witness,
                                    ProofJoin *join, uint64_t *remaining) {
    if (!goal.step || !program->proof_assumptions) return TC_DECIDED_DECLINED;
    uint32_t count = tc_length(terms, program->proof_assumptions);
    for (; search->assumed < visible; ++search->assumed, search->premise = 0) {
        size_t at = search->assumed;
        ProofNode node = search->nodes[at];
        if (node.phase != BEFORE_REWRITE) continue;
        if (!search->premise) search->premise = 1;
        for (; search->premise < count; ++search->premise) {
            if (!*remaining) return TC_DECIDED_INTERRUPTED;
            --*remaining;
            TcTerm premise = tc_item(terms, program->proof_assumptions, search->premise);
            TcGoal used;
            TcDecision status = assumed_transition(terms, program, premise, scope, node.value, node.sort,
                                                    goal.path, &used, remaining);
            if (status == TC_DECIDED_DECLINED) continue;
            if (status != TC_DECIDED_ADMITTED) return status;
            ProofPhase phase = answer_phase(goal);
            if (!goal.path && !search->typed && !tc_same_sort(terms, used.target_sort, goal.target_sort))
                continue;
            if (tc_observe_proofs(goal.observation)) {
                if (search->rank && node.rewrites >= search->rank) {
                    search->pending = true;
                    if (goal.path && search->requested &&
                        !proof_seen(search, used.target_sort, used.target, phase))
                        search->outside = true;
                    continue;
                }
            } else if (proof_seen(search, used.target_sort, used.target, phase)) continue;
            TcTerm edge = 0;
            if (witness) {
                TcTerm ref[] = {tc_symbol(terms, "hypothesis", 10), tc_integer(terms, search->premise)};
                edge = tc_expression(terms, ref, 2);
                if (!edge) return TC_DECIDED_NO_MEMORY;
                if (goal.path && !used.path) {
                    TcTerm fields[] = {tc_symbol(terms, "witness", 7), edge};
                    TcTerm body = tc_expression(terms, fields, 2);
                    used.places = goal.places;
                    if (!body) return TC_DECIDED_NO_MEMORY;
                    edge = tc_close_proof_claim(terms, used, (TcOpenScope){0}, body);
                    if (!edge) return TC_DECIDED_NO_MEMORY;
                }
            }
            if (!discover(search, used.target_sort, used.target, phase, at, edge))
                return TC_DECIDED_NO_MEMORY;
            ProofNode *child = &search->nodes[search->count - 1];
            child->contraction = true;
            child->height = node.height;
            child->rewrites = node.rewrites + 1;
            child->supplied = at == 0 && used.path == goal.path;
            if (join && join_paths(search, goal, search->count - 1, join)) {
                ++search->premise;
                return TC_DECIDED_ADMITTED;
            }
        }
    }
    return TC_DECIDED_DECLINED;
}

static TcDecision read_firings(TcTerms *terms, const TcPremiseTable *table, ProofSearch *search,
                                size_t at, TcPremiseRelation relation, TcGoal goal, TcOpenScope scope,
                                bool witness, ProofJoin *join, uint64_t *remaining) {
    size_t request = search->nodes[at].request[relation];
    if (request == SIZE_MAX) return TC_DECIDED_DECLINED;
    ProofPhase phase = relation == TC_STEP_EDGE && !goal.path ? AFTER_REWRITE : search->nodes[at].phase;
    TcTerm sort = phase == BEFORE_REWRITE ? goal.sort : goal.target_sort;
    size_t count = tc_premise_answer_count(table, request);
    for (size_t i = search->nodes[at].consumed[relation]; i < count; ++i) {
        if (remaining && !*remaining) return TC_DECIDED_INTERRUPTED;
        if (remaining) --*remaining;
        search->nodes[at].consumed[relation] = i + 1;
        TcPremiseAnswer answer = tc_premise_answer(terms, table, request, i, scope, search->nodes[at].spelling);
        if (!answer.statement) return TC_DECIDED_NO_MEMORY;
        if (!goal.path && !search->typed && answer.sort != sort) {
            if (relation == TC_EQUATION_EDGE) search->pending = true;
            continue;
        }
        if (search->omitted.used &&
            tc_memo_get(&search->omitted, state_key(answer.sort, answer.output))) continue;
        bool distinguish = tc_observe_proofs(goal.observation);
        if (distinguish) {
            if (relation == TC_EQUATION_EDGE && on_conversion_path(search, at, answer.sort, answer.output))
                continue;
            /* Keep proper steps and the conversions between them
             * independent. Refusing to follow an actual longer path
             * leaves the family open even after the table settles. */
            size_t depth = relation == TC_STEP_EDGE ? search->nodes[at].rewrites : search->nodes[at].conversions;
            if (search->rank && depth >= search->rank) {
                search->pending = true;
                if (goal.path && search->requested && !search->outside &&
                    !proof_seen(search, answer.sort, answer.output, phase))
                    search->outside = true;
                continue;
            }
        } else if (proof_seen(search, answer.sort, answer.output, phase)) continue;
        TcTerm edge = 0;
        if (witness) {
            TcTerm claim;
            TcDecision status = tc_open_premise_proof(terms, answer.proof, scope, &claim);
            if (status != TC_DECIDED_ADMITTED) return status;
            TcTerm path = tc_item(terms, claim, 4);
            /* Only equations leave the target. Orient the evidence here
             * so both path segments and single edges replay towards it. */
            if (phase == FROM_TARGET) {
                TcTerm parent = search->nodes[at].value;
                TcTerm original = tc_item(terms, path, 1);
                if (symmetric_edge(terms, original)) edge = tc_item(terms, original, 2);
                else {
                    TcTerm reverse[] = {tc_symbol(terms, "symmetry", 8), parent, original};
                    edge = tc_expression(terms, reverse, 3);
                }
                if (goal.path && edge) {
                    TcTerm fields[] = {tc_item(terms, path, 0), edge};
                    TcTerm proof = tc_expression(terms, fields, 2);
                    TcGoal segment = {.sort = answer.sort, .source = answer.output,
                                      .target_sort = search->nodes[at].sort, .target = parent};
                    edge = proof ? tc_close_proof_claim(terms, segment, (TcOpenScope){0}, proof) : 0;
                }
            } else if (goal.path) {
                TcGoal segment = {.sort = search->nodes[at].sort, .source = search->nodes[at].value,
                                  .target_sort = answer.sort, .target = answer.output, .step = relation == TC_STEP_EDGE};
                if (segment.step) segment.places = goal.places;
                edge = tc_close_proof_claim(terms, segment, (TcOpenScope){0}, path);
            } else edge = tc_item(terms, path, 1);
        }
        if ((witness && !edge) || !discover(search, answer.sort, answer.output, phase, at, edge))
            return TC_DECIDED_NO_MEMORY;
        ProofNode *child = &search->nodes[search->count - 1];
        child->spelling = answer.spelling;
        child->height = answer.height > search->nodes[at].height ? answer.height : search->nodes[at].height;
        child->replied = search->nodes[at].replied || tc_after_reply(table);
        child->contraction = relation == TC_STEP_EDGE;
        child->rewrites = search->nodes[at].rewrites + (size_t)child->contraction;
        child->conversions = child->contraction ? 0 : search->nodes[at].conversions + 1;
        if (join && join_paths(search, goal, search->count - 1, join)) return TC_DECIDED_ADMITTED;
    }
    return TC_DECIDED_DECLINED;
}

/* READER is the request whose frontier this is. It follows the questions of
 * its states from here on. */
static TcDecision ask_firings(TcTerms *terms, const ProgramView *program, TcGoal goal, TcOpenScope scope,
                               TcInternalPolicy internal, size_t reader,
                               ProofSearch *search, TcPremiseTable *table, size_t visible) {
    TcTerm target = goal.target ? goal.target : search->requested;
    while (search->asked < visible) {
        size_t at = search->asked++;
        ProofNode *node = &search->nodes[at];
        size_t count;
        TcTerm sort = node->sort;
        if (goal.step && node->phase == BEFORE_REWRITE &&
            (tc_request_at(terms, table, sort, node->value, goal.path ? 0 : target, scope, TC_STEP_EDGE, internal,
                           goal.places, node->spelling, &node->request[TC_STEP_EDGE], &count) != TC_STORE_READY ||
             !tc_follow_answers(table, node->request[TC_STEP_EDGE], reader, at)))
            return TC_DECIDED_NO_MEMORY;
        if (program->equations &&
            (tc_request_at(terms, table, sort, node->value, 0, scope, TC_EQUATION_EDGE, internal,
                           TC_DECLARED_PLACES, node->spelling, &node->request[TC_EQUATION_EDGE], &count) != TC_STORE_READY ||
             !tc_follow_answers(table, node->request[TC_EQUATION_EDGE], reader, at)))
            return TC_DECIDED_NO_MEMORY;
        if (program->equations && node->phase == answer_phase(goal) &&
            sort == goal.target_sort) {
            TcDecision offer = tc_suggest_endpoint(terms, table, node->request[TC_EQUATION_EDGE], scope, target);
            if (offer != TC_DECIDED_ADMITTED) return offer;
        }
    }
    return TC_DECIDED_ADMITTED;
}

static int state_order(const void *left, const void *right) {
    size_t a = *(const size_t *)left, b = *(const size_t *)right;
    return a < b ? -1 : a > b;
}

/* Read each answer at most once, at the states whose questions got one. New
 * ones wait behind those that a cut has left, so every state has its turn.
 * DECLINED means this frontier has no further join. The caller still owns
 * every discovered path. */
static TcDecision read_frontier(TcTerms *terms, TcPremiseTable *table, size_t reader, ProofSearch *search,
                                 TcGoal goal, TcOpenScope scope, bool witness,
                                 ProofJoin *join, uint64_t *remaining) {
    TcStates *awake = tc_awake_states(table, reader);
    if (awake->count > awake->left + 1)
        qsort(awake->item + awake->left, awake->count - awake->left, sizeof(*awake->item), state_order);
    TcDecision found = TC_DECIDED_DECLINED;
    size_t read = 0;
    for (; read < awake->count; ++read) {
        for (TcPremiseRelation relation = TC_STEP_EDGE; relation < TC_EDGE_RELATIONS && found == TC_DECIDED_DECLINED; ++relation)
            found = read_firings(terms, table, search, awake->item[read], relation, goal, scope, witness, join, remaining);
        if (found != TC_DECIDED_DECLINED) break;
    }
    awake->left = awake->count -= read;
    if (read && awake->count) memmove(awake->item, awake->item + read, awake->count * sizeof(*awake->item));
    return found;
}

/* A complete component disjoint from the other seed refutes an
 * equality. Include nodes just discovered in this round. Each of them
 * must have asked its own question and consumed all of its answers.
 * Directed steps and streams of distinct proofs have no such test. */
static bool closed_side(const ProofSearch *search, const TcPremiseTable *table, ProofPhase side) {
    bool present = false;
    for (size_t i = 0; i < search->count; ++i) {
        const ProofNode *node = &search->nodes[i];
        if (node->phase != side) continue;
        present = true;
        if (!tc_equation_exhausted(table, node->request[TC_EQUATION_EDGE],
                                   node->consumed[TC_EQUATION_EDGE])) return false;
    }
    return present;
}

/* A reached term asks for equations at its sort and, before the one proper
 * step, for rewrites. Retain the frontier for a caller that can yield. */
static TcPremiseRound search_round(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                    TcGoal goal, TcOpenScope scope, ProofSearch *search, TcPremiseTable *table,
                                    bool witness, ProofJoin *join, uint64_t *remaining) {
    size_t visible = search->count;
    TcDecision known = read_assumptions(terms, program, search, visible, goal, scope, witness, join, remaining);
    if (known != TC_DECIDED_DECLINED) return (TcPremiseRound){.status = known};
    TcDecision asked = ask_firings(terms, program, goal, scope, how->internal, TC_OUTERMOST, search, table, visible);
    if (asked != TC_DECIDED_ADMITTED) return (TcPremiseRound){.status = asked};
    TcPremiseRound round = tc_premise_round(terms, program, how, table, witness, NULL, remaining);
    if (round.status != TC_DECIDED_ADMITTED && round.status != TC_DECIDED_INTERRUPTED) return round;
    /* A finite table may feed infinitely many distinct paths. Charge
     * each use in a proof family even when no new demand was issued.
     * Each node remembers its next answer across a yield. */
    uint64_t *work = tc_observe_proofs(goal.observation) ? remaining : NULL;
    bool cut = round.cut || !*remaining;   /* nothing is left for the answers that wait */
    TcDecision found = read_frontier(terms, table, TC_OUTERMOST, search, goal, scope, witness, join, work);
    if (found != TC_DECIDED_DECLINED) return (TcPremiseRound){.status = found, .cut = cut && found == TC_DECIDED_INTERRUPTED};
    if (round.status == TC_DECIDED_ADMITTED && *remaining && !search->pending &&
        !goal.step && goal.target && !tc_observe_proofs(goal.observation)) {
        /* Where equations only cancel, a side without news can still be met by the other one. */
        bool source = closed_side(search, table, BEFORE_REWRITE), result = closed_side(search, table, FROM_TARGET);
        if (tc_cancels_only(table) ? source && result : source || result)
            return (TcPremiseRound){.status = TC_DECIDED_DECLINED};
    }
    round.ready |= search->count > visible;
    /* A cut may hide arbitrarily many walks but no new endpoint.
     * Once the demands settle, every recorded state has been expanded.
     * If even the cut edges stay inside that set, it excludes an absent
     * target. A present target still needs all its proof alternatives.
     * A pending premise or interrupted computation stays pending. */
    if (search->pending && !round.ready &&
        (!goal.path || !search->requested || search->outside ||
         proof_seen(search, goal.target_sort, search->requested, answer_phase(goal))))
        round.pending = true;
    if (round.status == TC_DECIDED_ADMITTED && !round.ready)
        round.status = round.pending ? TC_DECIDED_INTERRUPTED : goal.target ? TC_DECIDED_DECLINED : TC_DECIDED_ADMITTED;
    return round;
}

struct TcReachability {
    ProofSearch search;
    TcPremiseRelation relation;
    size_t *outputs, count, capacity;
    bool witness, selected;
};

TcReachability *tc_reachability_new(TcTerm sort, TcTerm value, TcPremiseRelation relation, uint32_t spelling) {
    TcReachability *reach = calloc(1, sizeof(*reach));
    if (!reach) return NULL;
    reach->relation = relation;
    reach->search.typed = true;
    if (!discover(&reach->search, sort, value, BEFORE_REWRITE, SIZE_MAX, 0)) {
        tc_reachability_free(reach);
        return NULL;
    }
    reach->search.nodes[0].spelling = spelling;
    return reach;
}

void tc_reachability_free(TcReachability *reach) {
    if (!reach) return;
    proof_free(&reach->search);
    free(reach->outputs);
    free(reach);
}

size_t tc_reachability_count(const TcReachability *reach) {
    return reach->selected || reach->relation == TC_MODULO_STEP ? reach->count : reach->search.count;
}

TcDecision tc_reachability_advance(TcTerms *terms, const ProgramView *program, TcPremiseTable *table, size_t request,
                                    TcReachability *reach, TcOpenScope scope, TcInternalPolicy internal, bool witness,
                                    bool *advanced, bool *pending, uint64_t *remaining) {
    ProofSearch *search = &reach->search;
    search->rank = program->proof_rank;
    reach->witness = witness;
    TcGoal goal = {.step = reach->relation != TC_EQUIVALENCE, .path = reach->relation == TC_REACHABILITY,
                   .observation = program->proof_alternatives ? TC_PROOF_DERIVATIONS : TC_PROOF_ENDPOINTS};
    size_t visible = search->count;
    TcDecision status = ask_firings(terms, program, goal, scope, internal, request, search, table, visible);
    if (status != TC_DECIDED_ADMITTED) return status;
    status = read_assumptions(terms, program, search, visible, goal, scope, witness, NULL, remaining);
    if (status == TC_DECIDED_DECLINED)
        status = read_frontier(terms, table, request, search, goal, scope, witness, NULL, remaining);
    /* A suspended reader has advanced its consumed offsets. Publish
     * exactly the corresponding new states before returning to it. */
    *advanced = search->count != visible;
    *pending = search->pending;
    /* For a single step only states reached after one rewrite are
     * answers. Earlier states are live requests for further equations. */
    if (reach->relation == TC_MODULO_STEP || (goal.path && program->proof_assumptions)) {
        size_t start = reach->selected ? visible : 0;
        reach->selected = true;
        for (size_t i = start; i < search->count; ++i) {
            if (search->nodes[i].phase != answer_phase(goal)) continue;
            /* The guard matcher already offers the direct citation.
             * Keep it in the graph for further joins, exactly once. */
            if (search->nodes[i].supplied) continue;
            if (reach->count == reach->capacity) {
                if (reach->capacity > SIZE_MAX / 2 / sizeof(size_t)) return TC_DECIDED_NO_MEMORY;
                size_t capacity = reach->capacity ? 2 * reach->capacity : 8;
                size_t *next = realloc(reach->outputs, capacity * sizeof(*next));
                if (!next) return TC_DECIDED_NO_MEMORY;
                reach->outputs = next;
                reach->capacity = capacity;
            }
            reach->outputs[reach->count++] = i;
        }
    }
    return status == TC_DECIDED_DECLINED ? TC_DECIDED_ADMITTED : status;
}

TcPremiseAnswer tc_reachability_answer(TcTerms *terms, const TcReachability *reach, size_t index, TcOpenScope scope) {
    const ProofSearch *search = &reach->search;
    if (index >= tc_reachability_count(reach)) return (TcPremiseAnswer){0};
    bool step = reach->relation == TC_MODULO_STEP;
    if (reach->selected) index = reach->outputs[index];
    const ProofNode *start = &search->nodes[0], *finish = &search->nodes[index];
    const char *name = step ? "step" : reach->relation == TC_EQUIVALENCE ? "equivalence" : "path";
    TcTerm fields[] = {tc_symbol(terms, name, strlen(name)), tc_encode_endpoint_sorts(terms, start->sort, finish->sort),
                       start->value, finish->value, 0};
    TcTerm statement = tc_expression(terms, fields, 4), proof = 0;
    if (reach->witness) {
        TcTerm path = build_witness(terms, search, (ProofJoin){index, SIZE_MAX});
        TcGoal goal = {.sort = start->sort, .source = start->value, .target_sort = finish->sort,
                       .target = finish->value, .step = reach->relation != TC_EQUIVALENCE,
                       .path = reach->relation == TC_REACHABILITY};
        if (!path) return (TcPremiseAnswer){0};
        if (step) {
            fields[4] = path;
            TcTerm claim = tc_expression(terms, fields, 5);
            proof = claim ? tc_close_premise_scope(terms, claim, scope) : 0;
        } else proof = tc_close_proof_claim(terms, goal, scope, path);
        if (!proof) return (TcPremiseAnswer){0};
    }
    return (TcPremiseAnswer){statement, proof, finish->value, finish->sort, finish->height, finish->spelling};
}

/* Every proper step needs a matching directed rule. In a presentation
 * with closed, range-restricted equations, rewriting an equation can
 * copy, move or erase existing subterms, or introduce its own symbols.
 * Include the carrier operations and units even when normalization has
 * erased them. A missing rigid constructor then rules out a pattern at
 * every position, including inside a hidden unit. */
typedef struct {
    size_t visited;
    bool available;
} SymbolUse;

typedef enum { SYMBOL_SOURCE, SYMBOL_EQUATION_INPUT, SYMBOL_EQUATION_OUTPUT, SYMBOL_REQUIRED } SymbolScan;

static bool scan_symbols(const TcTerms *terms, const ProgramView *program,
                         TcTerm root, TcTerm *todo, SymbolUse *uses, size_t pass,
                         SymbolScan mode, uint32_t locals, uint64_t *remaining) {
    size_t count = 0;
    todo[count++] = root;
    uses[root].visited = pass;
    size_t bound = 0;
    while (count) {
        if (!*remaining) return false;
        --*remaining;
        TcTerm term = todo[--count];
        TcKind kind = tc_kind(terms, term);
        if (mode != SYMBOL_REQUIRED) uses[term].available = true;
        if (kind == TC_UNKNOWN && mode != SYMBOL_REQUIRED) return false;
        if (kind == TC_LOCAL && mode == SYMBOL_EQUATION_INPUT) {
            if ((uint64_t)tc_value(terms, term) >= locals) return false;
            ++bound;
        }
        if (kind != TC_EXPRESSION || !tc_length(terms, term)) continue;
        TcTerm head = tc_item(terms, term, 0);
        uint32_t n = tc_length(terms, term);
        if (mode == SYMBOL_REQUIRED) {
            /* A native lambda preserves its body's rigid constructors.
             * An application can discard even a closed argument. */
            if (tc_kind(terms, head) == TC_STRING && tc_constructor(program, head)) {
                if (!uses[head].available) return false;
            } else if (!tc_builtin_collection_kind(terms, head) &&
                       tc_binder_tag(terms, term) != TC_BINDER_LAMBDA) continue;
        } else if (mode == SYMBOL_EQUATION_INPUT || mode == SYMBOL_EQUATION_OUTPUT) {
            TcBinderTag binder = tc_binder_tag(terms, term);
            if (binder == TC_BINDER_APPLY) {
                if (n < 2 || tc_kind(terms, tc_item(terms, term, 1)) != TC_LOCAL) return false;
                for (uint32_t j = 2; j < n; ++j)
                    if (tc_binder_tag(terms, tc_item(terms, term, j)) != TC_BINDER_INDEX) return false;
            } else if (binder != TC_BINDER_INDEX && binder != TC_BINDER_LAMBDA &&
                       (binder != TC_SYNTAX || (!tc_ground(terms, head) || tc_has_binding(terms, head))))
                return false;
        }
        /* A number can have all the symbols that numbers are written with, and needs that of its last digit. */
        TcTerm digits[3];
        bool number = tc_is_number(terms, term) && tc_digits_constructors(terms, digits);
        if (number) n = mode == SYMBOL_REQUIRED ? 0 : 3;
        for (uint32_t i = (mode == SYMBOL_REQUIRED); i < n; ++i) {
            TcTerm child = number ? digits[i] : tc_item(terms, term, i);
            if (uses[child].visited == pass) continue;
            uses[child].visited = pass;
            todo[count++] = child;
        }
    }
    return mode != SYMBOL_EQUATION_INPUT || bound == locals;
}

static bool requires_empty_relation(TcTerms *terms, const ProgramView *program, TcStoredRule rule) {
    for (uint32_t i = 0; i < rule.reads; ++i) {
        TcTerm premise = program->term[rule.terms + rule.takes + i];
        if (!tc_form_head(terms, premise, "relation") || tc_length(terms, premise) < 3) continue;
        TcTerm name = tc_item(terms, premise, 1), sorts = tc_item(terms, premise, 2);
        if (!tc_ground(terms, name) || !tc_ground(terms, sorts) || tc_has_binding(terms, sorts)) continue;
        TcTerm table = tc_relation_table(terms, program, name, sorts);
        if (table && tc_form_head(terms, table, "relation-table") && tc_length(terms, table) == 3)
            return true;
    }
    return false;
}

/* A finite proof must bottom out. A first step on a captured input
 * requires a smaller proof with the same constructor bound. The rigid
 * walk marks the slots known to come from the subject. A fresh request,
 * an explicit presentation list or a path can escape this argument. */
static bool needs_child_step(const TcTerms *terms, const ProgramView *program, TcStoredRule rule,
                             TcInternalPolicy internal, const SymbolUse *uses, size_t pass) {
    if (!rule.reads || internal == TC_INTERNAL_PRESENTED) return false;
    TcTerm first = program->term[rule.terms + rule.takes];
    TcPremiseRelation relation;
    if (!tc_transition_premise(terms, first, &relation) || relation != TC_STEP_EDGE) return false;
    TcTerm input = tc_item(terms, first, 2);
    return tc_kind(terms, input) == TC_LOCAL && uses[input].visited == pass;
}

static bool no_redex(TcTerms *terms, const ProgramView *program, TcTerm source,
                     TcInternalPolicy internal, uint64_t *remaining) {
    if (!program->equations || program->judgments ||
        program->proof_assumptions || !tc_ground(terms, source)) return false;
    SymbolUse *uses = calloc(terms->nodes, sizeof(*uses));
    TcTerm *todo = calloc(terms->nodes, sizeof(*todo));
    bool impossible = false;
    size_t pass = 0;
    if (!uses || !todo) goto done;
    if (!scan_symbols(terms, program, source, todo, uses, ++pass, SYMBOL_SOURCE, 0, remaining)) goto done;
    for (size_t j = 0; j < program->collections; ++j) {
        const TcCollectionLaw *law = &program->collection[j];
        uses[law->head].available = true;
        if (law->rest && !scan_symbols(terms, program, law->rest, todo, uses, ++pass, SYMBOL_SOURCE, 0, remaining))
            goto done;
        if (law->unit && !scan_symbols(terms, program, law->unit, todo, uses, ++pass, SYMBOL_SOURCE, 0, remaining))
            goto done;
    }
    for (size_t j = 0; j < program->rules; ++j) {
        TcStoredRule r = program->rule[j];
        if (!r.contextual || r.direction == TC_REWRITE) continue;
        if (r.reads || r.takes != 1 || r.makes != 1 || r.tells || r.check_count) goto done;
        if (!scan_symbols(terms, program, program->term[r.terms], todo, uses, ++pass,
                          SYMBOL_EQUATION_INPUT, r.locals, remaining) ||
            !scan_symbols(terms, program, program->term[r.terms+1], todo, uses, ++pass,
                          SYMBOL_EQUATION_OUTPUT, r.locals, remaining)) goto done;
    }
    for (size_t j = 0; j < program->rules; ++j) {
        TcStoredRule r = program->rule[j];
        if (!r.contextual || r.direction != TC_REWRITE || requires_empty_relation(terms, program, r)) continue;
        if (r.takes != 1) goto done;
        bool supported = scan_symbols(terms, program, program->term[r.terms], todo, uses, ++pass,
                                      SYMBOL_REQUIRED, 0, remaining);
        if (!*remaining) goto done;
        if (supported && !needs_child_step(terms, program, r, internal, uses, pass)) goto done;
    }
    impossible = true;
done:
    free(todo);
    free(uses);
    return impossible;
}

static TcPremiseRound seed_frontier(TcTerms *terms, const ProgramView *program, TcInternalPolicy internal,
                                    TcGoal goal, ProofSearch *search, ProofJoin *join, uint64_t *remaining) {
    *join = (ProofJoin){SIZE_MAX, SIZE_MAX};
    /* A restriction on visited vertices, not on how an individual
     * firing proves its premises. Apply it in both search directions. */
    if (goal.avoiding) {
        for (uint32_t i = 1; i < tc_length(terms, goal.avoiding); ++i) {
            if (!*remaining) return (TcPremiseRound){.status = TC_DECIDED_INTERRUPTED};
            --*remaining;
            TcTerm entry = tc_item(terms, goal.avoiding, i);
            TcTerm s = tc_item(terms, entry, 1), v = tc_item(terms, entry, 2);
            if (!tc_memo_put(&search->omitted, state_key(s, v), v))
                return (TcPremiseRound){.status = TC_DECIDED_NO_MEMORY};
        }
        if (tc_memo_get(&search->omitted, state_key(goal.sort, goal.source)) ||
            tc_memo_get(&search->omitted, state_key(goal.target_sort, goal.target)))
            return (TcPremiseRound){.status = TC_DECIDED_DECLINED};
    }
    /* A step modulo equations still needs a directed rule. Even an infinite
     * equation class gives no successors in a step-free presentation. */
    if (goal.step && !goal.path) {
        bool rewrites = false;
        for (size_t i = 0; i < program->rules && !rewrites; ++i)
            rewrites = program->rule[i].contextual && program->rule[i].direction == TC_REWRITE;
        if (!rewrites && program->proof_assumptions)
            for (uint32_t i = 1; !rewrites && i < tc_length(terms, program->proof_assumptions); ++i) {
                TcTerm p = tc_item(terms, program->proof_assumptions, i);
                rewrites = tc_form_head(terms, p, "step") || tc_form_head(terms, p, "scope");
            }
        if (!rewrites || no_redex(terms, program, goal.source, internal, remaining))
            return (TcPremiseRound){.status = goal.target ? TC_DECIDED_DECLINED : TC_DECIDED_ADMITTED};
    }
    search->typed = goal.path || tc_observe_sorts(goal.observation);
    if (!discover(search, goal.sort, goal.source, BEFORE_REWRITE, SIZE_MAX, 0))
        return (TcPremiseRound){.status = TC_DECIDED_NO_MEMORY};
    search->nodes[0].spelling = goal.source == program->displayed ? program->spelling : goal.source_names;
    if ((!goal.step || goal.path) && goal.source == goal.target && goal.sort == goal.target_sort) {
        *join = (ProofJoin){0, SIZE_MAX};
        return (TcPremiseRound){.status = TC_DECIDED_ADMITTED};
    }
    if (!goal.step && !program->equations)
        return (TcPremiseRound){.status = goal.target ? TC_DECIDED_DECLINED : TC_DECIDED_ADMITTED};
    if (program->equations && goal.target &&
        !discover(search, goal.target_sort, goal.target, FROM_TARGET, SIZE_MAX, 0))
        return (TcPremiseRound){.status = TC_DECIDED_NO_MEMORY};
    return (TcPremiseRound){.status = TC_DECIDED_ADMITTED, .ready = true};
}

static TcDecision search_frontier(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                   TcGoal goal, TcOpenScope scope, ProofSearch *search,
                                   ProofJoin *join, uint64_t *remaining) {
    TcPremiseRound round = seed_frontier(terms, program, how->internal, goal, search, join, remaining);
    if (!round.ready) return round.status;
    TcPremiseTable *table = tc_premise_table_new(terms, program);
    if (!table) return TC_DECIDED_NO_MEMORY;
    do {
        round = search_round(terms, program, how, goal, scope, search, table, false, join, remaining);
    } while (round.status == TC_DECIDED_ADMITTED && round.ready);
    tc_premise_table_free(table);
    return round.status;
}

TcDecision tc_form_goal(TcTerms *terms, const ProgramView *program, TcGoal *goal,
                         TcOpenScope scope, uint64_t *remaining) {
    if (!goal->target_sort) goal->target_sort = goal->sort;
    if (!goal->step && goal->target_sort != goal->sort) return TC_DECIDED_DECLINED;
    if (!program->reading_witness && tc_unavailable_point(terms, program, goal->source))
        return TC_DECIDED_INTERRUPTED;
    TcDecision status = normal_presentation(terms, program, &goal->source, goal->sort, scope,
                                           &goal->source_names, remaining);
    if (status == TC_DECIDED_ADMITTED && goal->target)
        status = normal_presentation(terms, program, &goal->target, goal->target_sort, scope,
                                     &goal->target_names, remaining);
    return status;
}

bool tc_decode_proof_goal(TcTerms *terms, TcTerm proof, TcGoal *goal) {
    if (!tc_form_head(terms, proof, "prove") || tc_length(terms, proof) != 6) return false;
    TcTerm op = tc_item(terms, proof, 3);
    bool path = tc_symbol_is(terms, op, "~>*");
    *goal = (TcGoal){.source = tc_item(terms, proof, 2), .target = tc_item(terms, proof, 4),
                     .step = path || tc_symbol_is(terms, op, "~>"), .path = path, .witness = tc_item(terms, proof, 5)};
    return (goal->step || tc_symbol_is(terms, op, "=")) &&
        tc_decode_endpoint_sorts(terms, tc_item(terms, proof, 1), &goal->sort, &goal->target_sort);
}

TcTerm tc_close_proof_claim(TcTerms *terms, TcGoal goal, TcOpenScope scope, TcTerm witness) {
    const char *separator = goal.path ? "~>*" : goal.step ? "~>" : "=";
    TcTerm fields[] = {tc_symbol(terms, "prove", 5), tc_encode_endpoint_sorts(terms, goal.sort, goal.target_sort),
                       goal.source, tc_symbol(terms, separator, strlen(separator)), goal.target, witness};
    TcTerm written = tc_expression(terms, fields, 6);
    if (written && goal.places == TC_COMPATIBLE_PLACES) {
        TcTerm wrapper[] = {tc_symbol(terms, "compatible", 10), written};
        written = tc_expression(terms, wrapper, 2);
    }
    return written ? tc_close_premise_scope(terms, written, scope) : 0;
}

/* Carry the caller's names through a closed telescope. Search and replay
 * open it with their own rigid names. */
static TcDecision reopen_goal(TcTerms *terms, TcGoal *goal, TcOpenScope caller, TcSortEntry **opened) {
    *opened = NULL;
    if (!caller.count) return TC_DECIDED_ADMITTED;
    bool targeted = goal->target != 0;
    TcTerm annotation = tc_encode_endpoint_sorts(terms, goal->sort,
                                                 goal->target_sort ? goal->target_sort : goal->sort);
    TcTerm fields[] = {tc_symbol(terms, "arguments", 9), annotation, goal->source, goal->target};
    TcTerm tuple = annotation ? tc_expression(terms, fields, targeted ? 4 : 3) : 0;
    TcTerm closed = tuple ? tc_close_premise_scope(terms, tuple, caller) : 0;
    if (!closed) return TC_DECIDED_NO_MEMORY;
    size_t count;
    TcDecision status = tc_fresh_proof_scope(terms, closed, opened, &count);
    if (status == TC_DECIDED_ADMITTED)
        status = tc_open_premise_proof(terms, closed, (TcOpenScope){*opened, count}, &tuple);
    if (status == TC_DECIDED_ADMITTED) {
        TcTerm target_sort;
        if (!tc_decode_endpoint_sorts(terms, tc_item(terms, tuple, 1), &goal->sort, &target_sort))
            return TC_DECIDED_DECLINED;
        if (goal->target_sort) goal->target_sort = target_sort;
        goal->source = tc_item(terms, tuple, 2);
        if (targeted) goal->target = tc_item(terms, tuple, 3);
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
    size_t returned[2];     /* without a reply, and after one */
    bool replied;           /* the last result was one of those after a reply */
    TcTerm unknown;         /* the free atoms of the question, if one of them stands for a collection */
    TcProofCursor *value;   /* the question at one value of these collections */
    uint32_t members, most; /* of each collection, now and at last */
    bool ready, answered;
    TcDecision status;
};

/* A free atom of a question can stand for a collection, or for a
 * function to collections. Then nothing is known about its members.
 * Gives the sort of the collection and the number of arguments. */
static TcTerm unknown_collection(TcTerms *terms, const ProgramView *program, TcTerm atom, uint32_t *arguments,
                                 uint64_t *remaining) {
    if (!tc_unknown_value(terms, program, atom)) return 0;
    TcTerm sort = tc_item(terms, tc_item(terms, atom, 0), 1), domain, range;
    TcBinder *binder = NULL;
    for (*arguments = 0; tc_function_scope(terms, &binder, sort, 0, &domain, &range, remaining) == TC_DECIDED_ADMITTED;
         ++*arguments) sort = range;
    tc_binder_free(binder);
    if (tc_builtin_collection_kind(terms, sort)) return sort;
    for (size_t i = 0; i < program->collections; ++i)
        if (program->collection[i].rest == sort) return sort;
    return 0;
}

/* Without assumptions only a Free atom in an endpoint can name an unknown
 * collection. Skip the uncharged walk when both endpoints exclude Free. */
static TcDecision unknown_collections(TcProofCursor *cursor, uint64_t *remaining) {
    const TcNode *nodes = cursor->terms->node;
    if (!cursor->program.proof_assumptions && (nodes[cursor->written.source].ground & TC_NODE_NO_FREE) &&
        (!cursor->written.target || (nodes[cursor->written.target].ground & TC_NODE_NO_FREE)))
        return TC_DECIDED_ADMITTED;
    ProgramView question = {.proof_assumptions = cursor->program.proof_assumptions,
                            .question_input = cursor->written.source, .question_output = cursor->written.target};
    TcTerm atoms;
    uint32_t arguments;
    uint64_t unpaid = UINT64_MAX;
    TcDecision status = tc_question_atoms(cursor->terms, &question, 0, &atoms,
                                          question.proof_assumptions ? remaining : &unpaid);
    for (uint32_t i = 0; status == TC_DECIDED_ADMITTED && atoms && i < tc_length(cursor->terms, atoms); ++i)
        if (unknown_collection(cursor->terms, &cursor->program, tc_item(cursor->terms, atoms, i), &arguments, remaining))
            cursor->unknown = atoms;
    return status;
}

void tc_proof_cursor_free(TcProofCursor *cursor) {
    if (!cursor) return;
    tc_proof_cursor_free(cursor->value);
    tc_premise_table_free(cursor->table);
    proof_free(&cursor->search);
    free(cursor->caller);
    free(cursor->opened);
    free(cursor);
}

TcDecision tc_proof_cursor_open(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                TcGoal goal, TcOpenScope caller, uint64_t *remaining, TcProofCursor **result) {
    *result = NULL;
    if (!goal.source || (goal.path && !goal.step) || caller.count > SIZE_MAX / sizeof(TcSortEntry))
        return TC_DECIDED_DECLINED;
    TcProofCursor *cursor = calloc(1, sizeof(*cursor));
    if (!cursor) return TC_DECIDED_NO_MEMORY;
    cursor->terms = terms;
    cursor->program = *program;
    cursor->program.question_input = goal.source;
    cursor->program.question_output = goal.target;
    cursor->program.proof_alternatives = tc_observe_proofs(goal.observation);
    cursor->search.rank = program->proof_rank;
    cursor->program.cancellation = (TcCancellation){0};
    cursor->how = how;
    cursor->names = caller.count;
    TcDecision status = reopen_goal(terms, &goal, caller, &cursor->opened);
    cursor->written = goal;
    TcOpenScope scope = {cursor->opened, cursor->names};
    cursor->join = (ProofJoin){SIZE_MAX, SIZE_MAX};
    if (status == TC_DECIDED_ADMITTED) status = unknown_collections(cursor, remaining);
    if (status == TC_DECIDED_ADMITTED) status = tc_form_goal(terms, &cursor->program, &goal, scope, remaining);
    if (status == TC_DECIDED_ADMITTED && caller.count) {
        cursor->caller = malloc(caller.count * sizeof(*cursor->caller));
        if (cursor->caller) memcpy(cursor->caller, caller.name, caller.count * sizeof(*cursor->caller));
        else status = TC_DECIDED_NO_MEMORY;
    }
    if (status == TC_DECIDED_ADMITTED) {
        /* A proof observation filters the forward stream by the typed
         * endpoint. An existential check may stop at its first join. */
        if (goal.target && tc_observe_proofs(goal.observation)) {
            cursor->search.requested = goal.target;
            goal.target = 0;
        }
        TcPremiseRound seed = seed_frontier(terms, program, how->internal, goal,
                                           &cursor->search, &cursor->join, remaining);
        cursor->status = status = seed.status;
        if (status == TC_DECIDED_DECLINED && cursor->unknown) status = TC_DECIDED_ADMITTED;
        cursor->ready = seed.ready;
        if (seed.ready) {
            cursor->table = tc_premise_table_new(terms, &cursor->program);
            if (!cursor->table || (program->cancellation.outer && goal.target && !program->proof_assumptions &&
                                   !program->judgments && !tc_cancel_only(cursor->table, terms, program)))
                status = TC_DECIDED_NO_MEMORY;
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

/* What is found without a reply and what comes after one are given in turns.
 * A judgment can be a premise of itself. Then each result brings further ones,
 * and those must not keep the others waiting. */
static ProofJoin next_result(TcProofCursor *cursor) {
    if (cursor->goal.target) {
        if (cursor->returned[0] || cursor->join.source == SIZE_MAX) return (ProofJoin){SIZE_MAX, SIZE_MAX};
        cursor->returned[0] = 1;
        return cursor->join;
    }
    const ProofSearch *search = &cursor->search;
    ProofPhase finish = answer_phase(cursor->goal);
    for (int k = 0; k < 2; ++k) {
        bool replied = cursor->replied == (k != 0);
        for (size_t *next = &cursor->returned[replied]; *next < search->count;) {
            size_t at = (*next)++;
            const ProofNode *node = &search->nodes[at];
            if (node->phase != finish || node->replied != replied ||
                (search->requested && (search->requested != node->value ||
                                       cursor->goal.target_sort != node->sort))) continue;
            cursor->replied = replied;
            return (ProofJoin){at, SIZE_MAX};
        }
    }
    return (ProofJoin){SIZE_MAX, SIZE_MAX};
}

/* A member that occurs nowhere else. In a collection of collections it
 * is one that has such a member. */
static TcTerm new_member(TcTerms *terms, const ProgramView *program, TcTerm sort) {
    TcTerm inner = tc_element_sort(terms, program, sort);
    if (inner) {
        TcTerm items[] = {sort, new_member(terms, program, inner)};
        return items[1] ? tc_expression(terms, items, 2) : 0;
    }
    TcTerm tag[] = {tc_symbol(terms, "Free", 4), sort};
    TcTerm atom[] = {tc_expression(terms, tag, 2), tc_private_name(terms)};
    return atom[0] && atom[1] ? tc_expression(terms, atom, 2) : 0;
}

static TcTerm new_collection(TcTerms *terms, const ProgramView *program, TcTerm sort, uint32_t members,
                             uint32_t arguments) {
    TcTerm *items = calloc((size_t)members + 1, sizeof(*items));
    if (!items) return 0;
    items[0] = sort;
    TcTerm element = tc_element_sort(terms, program, sort), value = 0;
    bool made = element || !members;
    for (uint32_t i = 1; made && i <= members; ++i) made = (items[i] = new_member(terms, program, element)) != 0;
    if (made) value = tc_expression(terms, items, members + 1);
    free(items);
    for (; value && arguments; --arguments) value = tc_binding_form(terms, TC_BINDER_LAMBDA, &value, 1);
    return value;
}

/* The largest number of members in a collection of the rules. */
static uint32_t most_members(const TcTerms *terms, const ProgramView *program) {
    uint32_t *stack = NULL, most = 0;
    size_t depth = 0, capacity = 0;
    TcTermMemo seen = {0};
    bool kept = true;
    for (size_t i = 0; kept && i < program->terms; ++i)
        kept = !program->term[i] || tc_push_u32(realloc, &stack, &depth, &capacity, program->term[i]);
    while (kept && depth) {
        TcTerm term = stack[--depth];
        if (tc_kind(terms, term) != TC_EXPRESSION || !tc_length(terms, term) || tc_memo_get(&seen, term)) continue;
        kept = tc_memo_put(&seen, term, term);
        uint32_t width = tc_length(terms, term);
        TcTerm head = tc_item(terms, term, 0);
        if (width - 1 > most && (tc_builtin_collection_kind(terms, head) ||
                                 tc_collection_law(program->collection, program->collections, head))) most = width - 1;
        for (uint32_t i = 0; kept && i < width; ++i)
            kept = tc_push_u32(realloc, &stack, &depth, &capacity, tc_item(terms, term, i));
    }
    free(stack);
    free(seen.slots);
    return most;
}

/* The same question about unknown collections of the given size, with new
 * members. A question that cannot be formed there tells nothing. */
static TcDecision open_at_value(TcProofCursor *cursor, uint64_t *remaining) {
    TcTerms *terms = cursor->terms;
    TcOpenScope scope = {cursor->opened, cursor->names};
    TcGoal goal = cursor->written;
    if (!goal.target_sort) goal.target_sort = goal.sort;
    TcTerm premises = cursor->program.proof_assumptions;
    TcTerm fields[] = {tc_symbol(terms, "arguments", 9), goal.sort, goal.target_sort, goal.source, goal.target,
                       premises};
    TcTerm question = tc_expression(terms, fields, premises ? 6 : 5);
    TcBinder *binder = tc_binder_new(terms);
    for (uint32_t i = 0; binder && question && i < tc_length(terms, cursor->unknown); ++i) {
        uint32_t arguments;
        TcTerm atom = tc_item(terms, cursor->unknown, i);
        TcTerm sort = unknown_collection(terms, &cursor->program, atom, &arguments, remaining);
        if (!sort) continue;
        TcTerm value = new_collection(terms, &cursor->program, sort, cursor->members, arguments);
        TcTerm function = value ? tc_binder_abstract(terms, atom, question) : 0;
        question = function ? tc_binder_substitute(binder, tc_item(terms, function, 1), value) : 0;
    }
    tc_binder_free(binder);
    if (!binder || !question) return TC_DECIDED_NO_MEMORY;
    if (tc_has_binding(terms, question)) {
        uint32_t unknowns = 0;
        TcScopedVerdict reduced = tc_scoped_request(terms, TC_SCOPED_NORMALIZE, question, 0, 0,
                                                    &question, &unknowns, remaining);
        if (reduced == TC_SCOPED_NO_MEMORY) return TC_DECIDED_NO_MEMORY;
        if (reduced != TC_SCOPED_ADMITTED) return TC_DECIDED_INTERRUPTED;
    }
    TcDecision status = tc_normalize_value(terms, question, true, &cursor->program, &question, remaining);
    if (status == TC_DECIDED_DECLINED) return TC_DECIDED_INTERRUPTED;
    if (status != TC_DECIDED_ADMITTED) return status;
    ProgramView program = cursor->program;
    if (premises) program.proof_assumptions = tc_item(terms, question, 5);
    goal = (TcGoal){.sort = tc_item(terms, question, 1), .target_sort = tc_item(terms, question, 2),
                    .source = tc_item(terms, question, 3), .target = tc_item(terms, question, 4),
                    .step = goal.step, .path = goal.path, .places = goal.places};
    program.question_input = goal.source;
    program.question_output = goal.target;
    TcGoal formed = goal;
    status = tc_form_goal(terms, &program, &formed, scope, remaining);
    if (status == TC_DECIDED_DECLINED) return TC_DECIDED_INTERRUPTED;
    if (status != TC_DECIDED_ADMITTED) return status;
    return tc_proof_cursor_open(terms, &program, cursor->how, goal, scope, remaining, &cursor->value);
}

/* A schematic question asks for every value of its parameters, so one
 * value without a proof refutes it. The proof of an open term has an
 * instance at each value of its names as well. Ask at a few sizes of the
 * unknown collections, up to one more than any rule writes. The question
 * stays unfinished if none of these values refutes it. */
static TcProofAnswer ask_at_values(TcProofCursor *cursor, uint64_t *remaining) {
    bool cut = false;
    if (!cursor->most) cursor->most = most_members(cursor->terms, &cursor->program) + 1;
    while (*remaining && cursor->members <= cursor->most) {
        TcProofAnswer answer = {0};
        if (cursor->value) answer = tc_proof_cursor_next(cursor->value, TC_PROOF_WHEN_NEEDED, remaining);
        else {
            answer.status = open_at_value(cursor, remaining);
            answer.more = answer.status == TC_DECIDED_ADMITTED;
            answer.cut = !answer.more;
        }
        cut = answer.cut;
        if (!answer.claim && answer.more) continue;
        if (!answer.claim && answer.status == TC_DECIDED_INTERRUPTED && !*remaining) break;
        if (!answer.claim && answer.status != TC_DECIDED_INTERRUPTED) {
            if (answer.status == TC_DECIDED_ADMITTED || answer.status == TC_DECIDED_DECLINED)
                answer.status = tc_goal_listing(cursor->written) ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
            return answer;
        }
        tc_proof_cursor_free(cursor->value);
        cursor->value = NULL;
        ++cursor->members;
    }
    return (TcProofAnswer){.status = TC_DECIDED_INTERRUPTED, .more = cursor->members <= cursor->most, .cut = cut};
}

/* A question about a judgment got an answer. The search goes on there, also
 * if it had come to its end. One proof of a fixed claim is enough. */
static bool wake_cursor(TcProofCursor *cursor, size_t question) {
    if (!cursor || (cursor->goal.target && cursor->returned[0])) return true;
    cursor->ready = cursor->ready || cursor->table;
    return (!cursor->table || tc_wake_judgment(cursor->table, question)) && wake_cursor(cursor->value, question);
}

/* The parent path runs from the known right end to the enumerated
 * left one. Retain the actual rule, position and premises of each
 * edge, reversing its direction and the order of the path. */
static TcTerm inverse_equation(TcTerms *terms, const ProofSearch *search, size_t at) {
    size_t count = 1;
    for (size_t i = at; search->nodes[i].parent != SIZE_MAX; i = search->nodes[i].parent) ++count;
    if (count > UINT32_MAX || count > SIZE_MAX / sizeof(TcTerm)) return 0;
    TcTerm *path = calloc(count, sizeof(*path));
    if (!path) return 0;
    path[0] = tc_symbol(terms, "witness", 7);
    for (size_t i = 1; i < count; ++i) {
        TcTerm edge = search->nodes[at].edge;
        at = search->nodes[at].parent;
        if (symmetric_edge(terms, edge)) path[i] = tc_item(terms, edge, 2);
        else {
            TcTerm reverse[] = {tc_symbol(terms, "symmetry", 8), search->nodes[at].value, edge};
            path[i] = tc_expression(terms, reverse, 3);
        }
        if (!path[i]) { free(path); return 0; }
    }
    TcTerm result = tc_expression(terms, path, (uint32_t)count);
    free(path);
    return result;
}

static TcProofAnswer cursor_next(TcProofCursor *cursor, TcProofSearching searching, uint64_t *remaining,
                                 bool from_right) {
    TcTerms *terms = cursor->terms;
    TcOpenScope scope = {cursor->opened, cursor->names};
    const TcJudgmentPremises *calls = cursor->program.judgments;
    for (size_t question; searching != TC_PROOF_AT_HAND && calls && calls->news && calls->news(calls->state, &question);)
        if (!wake_cursor(cursor, question)) return (TcProofAnswer){.status = TC_DECIDED_NO_MEMORY};
    ProofJoin join = searching == TC_PROOF_GO_ON && cursor->ready ? (ProofJoin){SIZE_MAX, SIZE_MAX} : next_result(cursor);
    bool cut = false;
    if (join.source == SIZE_MAX && searching == TC_PROOF_AT_HAND)
        return (TcProofAnswer){.status = TC_DECIDED_ADMITTED, .more = true};
    if (join.source == SIZE_MAX && cursor->ready && *remaining) {
        TcPremiseRound round = search_round(terms, &cursor->program, cursor->how, cursor->goal, scope,
                                            &cursor->search, cursor->table, true, &cursor->join, remaining);
        cursor->status = round.status;
        cut = round.cut;
        cursor->ready = round.status == TC_DECIDED_ADMITTED ? round.ready :
                        round.status == TC_DECIDED_INTERRUPTED && !*remaining;
        join = next_result(cursor);
    }
    if (join.source == SIZE_MAX) {
        TcDecision status = cursor->ready && !*remaining ? TC_DECIDED_INTERRUPTED : cursor->status;
        if (cursor->unknown && !cursor->ready && (status == TC_DECIDED_ADMITTED || status == TC_DECIDED_DECLINED ||
                                                  status == TC_DECIDED_INTERRUPTED)) {
            if (cursor->written.target && !cursor->answered) return ask_at_values(cursor, remaining);
            status = TC_DECIDED_INTERRUPTED;
        }
        return (TcProofAnswer){.status = status, .more = cursor->ready, .cut = cut};
    }
    cursor->answered = true;
    TcGoal goal = cursor->written;
    if (!goal.target) {
        const ProofNode *end = &cursor->search.nodes[join.source];
        goal.target = end->value;
        goal.target_sort = end->sort;
    }
    TcTerm value = goal.target;
    TcTerm witness;
    if (from_right) {
        witness = inverse_equation(terms, &cursor->search, join.source);
        goal.target = goal.source;
        goal.source = value;
    } else witness = build_witness(terms, &cursor->search, join);
    if (!witness) return (TcProofAnswer){.status = TC_DECIDED_NO_MEMORY};
    TcTerm claim = tc_close_proof_claim(terms, goal, scope, witness);
    if (!claim) return (TcProofAnswer){.status = TC_DECIDED_NO_MEMORY};
    if (scope.count) {
        TcTerm closed = tc_close_premise_scope(terms, value, scope);
        if (!closed) return (TcProofAnswer){.status = TC_DECIDED_NO_MEMORY};
        TcDecision status = tc_open_premise_proof(terms, closed, (TcOpenScope){cursor->caller, scope.count}, &value);
        if (status != TC_DECIDED_ADMITTED) return (TcProofAnswer){.status = status};
    }
    return (TcProofAnswer){.status = TC_DECIDED_ADMITTED, .more = !cursor->goal.target, .cut = cut,
                           .value = value, .claim = claim, .sort = goal.target_sort,
                           .spelling = cursor->search.nodes[join.source].spelling};
}

TcProofAnswer tc_proof_cursor_next(TcProofCursor *cursor, TcProofSearching searching, uint64_t *remaining) {
    return cursor_next(cursor, searching, remaining, false);
}

TcProofAnswer tc_proof_cursor_sources(TcProofCursor *cursor, TcProofSearching searching, uint64_t *remaining) {
    if (cursor->written.step || cursor->written.target) return (TcProofAnswer){.status = TC_DECIDED_DECLINED};
    return cursor_next(cursor, searching, remaining, true);
}

static TcTerm observation_witness(const TcTerms *terms, TcGoal goal, TcTerm claim) {
    if (goal.places == TC_COMPATIBLE_PLACES) claim = tc_item(terms, claim, 1);
    return tc_item(terms, claim, 5);
}

static TcDecision find_proof(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                             TcGoal goal, uint64_t *remaining, TcTerm *claim) {
    TcProofCursor *cursor;
    TcDecision status = tc_proof_cursor_open(terms, program, how, goal, (TcOpenScope){0}, remaining, &cursor);
    if (status != TC_DECIDED_ADMITTED) return status;
    TcProofAnswer answer;
    do { answer = tc_proof_cursor_next(cursor, TC_PROOF_WHEN_NEEDED, remaining); } while (!answer.claim && answer.more && *remaining);
    tc_proof_cursor_free(cursor);
    *claim = answer.claim;
    return !answer.claim && answer.status == TC_DECIDED_ADMITTED ? TC_DECIDED_DECLINED : answer.status;
}

static TcDecision write_endpoints(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                  TcGoal goal, uint64_t *remaining, FILE *out) {
    TcProofCursor *cursor;
    TcDecision status = tc_proof_cursor_open(terms, program, how, goal, (TcOpenScope){0}, remaining, &cursor);
    if (status != TC_DECIDED_ADMITTED) return status;
    for (;;) {
        TcProofAnswer answer = tc_proof_cursor_next(cursor, TC_PROOF_WHEN_NEEDED, remaining);
        status = answer.status;
        if (answer.value) {
            if (tc_lists_claims(goal)) {
                fputs(goal.path ? "(reached " : "(edge ", out);
                tc_print(terms, answer.claim, out);
            } else {
                fputs(goal.places == TC_COMPATIBLE_PLACES ? "(compatible-successor " : "(successor ", out);
                tc_print_spelling(terms, answer.value, answer.spelling, out);
                fputc(' ', out);
                tc_print(terms, observation_witness(terms, goal, answer.claim), out);
            }
            if (fputs(")\n", out) == EOF || ferror(out)) { status = TC_DECIDED_HOST_ERROR; break; }
        } else if (!answer.more || !*remaining) break;
    }
    tc_proof_cursor_free(cursor);
    return status;
}

/* A witness can bind evidence once and cite it at several premise ports.
 * Open its applications by syntax substitution before replay checks the
 * assembled witness at the original claim. */
static TcDecision open_proof_application(TcTerms *terms, TcTerm *witness, uint64_t *remaining) {
    if (tc_binder_tag(terms, *witness) != TC_BINDER_APPLY) return TC_DECIDED_ADMITTED;
    TcBinder *binder = tc_binder_new(terms);
    if (!binder) return TC_DECIDED_NO_MEMORY;
    TcDecision status = TC_DECIDED_ADMITTED;
    while (status == TC_DECIDED_ADMITTED && tc_binder_tag(terms, *witness) == TC_BINDER_APPLY) {
        uint32_t length = tc_length(terms, *witness);
        if (length < 3) { status = TC_DECIDED_DECLINED; break; }
        uint32_t count = length - 2;
        if (*remaining < count) { *remaining = 0; status = TC_DECIDED_INTERRUPTED; break; }
        *remaining -= count;
        TcTerm function = tc_item(terms, *witness, 1);
        TcTerm application = *witness;
        for (uint32_t i = 0; i < count;) {
            uint32_t opened;
            function = tc_binder_open_fields(binder, function, application, i + 2, count - i, &opened);
            if (!function) { status = TC_DECIDED_NO_MEMORY; break; }
            if (!opened) { status = TC_DECIDED_DECLINED; break; }
            i += opened;
        }
        *witness = function;
    }
    tc_binder_free(binder);
    return status;
}

/* Build once for this replay. A missing index costs a scan, so small
 * presentations and allocation failure use the linear implementation. */
static TcReplayIndex replay_index(const ProgramView *p) {
    TcReplayIndex index = {0};
    if (p->rules < 32 || p->rules >= UINT32_MAX || getenv("CETTA_TCALC_REPLAY_SCAN")) return index;
    size_t buckets = 32;
    while (buckets < p->rules) {
        if (buckets > SIZE_MAX / 2) return index;
        buckets *= 2;
    }
    if (buckets > SIZE_MAX / sizeof(uint32_t) || p->rules > SIZE_MAX / sizeof(uint32_t) - buckets) return index;
    index.head = calloc(buckets + p->rules, sizeof(*index.head));
    if (!index.head) return index;
    index.next = index.head + buckets;
    index.mask = buckets - 1;
    for (size_t i = p->rules; i--;) {
        const char *label = p->name + p->rule[i].name;
        size_t slot = tc_replay_bucket(label, strlen(label), index.mask);
        index.next[i] = index.head[slot];
        index.head[slot] = (uint32_t)i + 1;
    }
    return index;
}

/* Check the root and every citation against one fixed presentation.
 * Premise policy, hypotheses and witness choices still belong to each edge. */
static TcDecision check_goal(TcTerms *terms, const ProgramView *presentation, const TcInterpretation *how,
                             TcGoal *goal, TcOpenScope scope, uint64_t *remaining, TcTerm *reading,
                             ProofCitations *citations) {
    ProgramView program = *presentation;
    program.cancellation = (TcCancellation){0};
    if (!program.reading_witness) {
        program.question_input = goal->source;
        program.question_output = goal->target;
    }
    TcTerm atoms = 0;
    TcQuestionAtoms free_atoms = {.question = &program, .atoms = &atoms};
    program.atoms = &free_atoms;
    program.items_before = terms->items;
    TcDecision status = tc_form_goal(terms, &program, goal, scope, remaining);
    if (status == TC_DECIDED_ADMITTED) {
        program.reading_witness = true;
        TcReplayIndex index = replay_index(&program);
        program.replay_index = index.head ? &index : NULL;
        status = replay_goal(terms, &program, how, *goal, scope, remaining, reading, citations);
        free(index.head);
    }
    return status;
}

/* A decision, unless a term it needed could not be made. */
static TcDecision with_memory(const TcTerms *terms, TcDecision status) {
    return terms->failed ? TC_DECIDED_NO_MEMORY : status;
}

TcDecision tc_check_proof_claim(TcTerms *terms, const ProgramView *presentation, const TcInterpretation *how,
                                TcTerm claim, uint64_t *remaining, TcTerm *reading, bool shared) {
    TcSortEntry *opened;
    size_t count;
    TcDecision status = tc_fresh_proof_scope(terms, claim, &opened, &count);
    if (status != TC_DECIDED_ADMITTED) return with_memory(terms, status);
    TcOpenScope scope = {opened, count};
    TcTerm written;
    status = tc_open_premise_proof(terms, claim, scope, &written);
    if (status == TC_DECIDED_ADMITTED) {
        TcGoal goal;
        bool compatible = tc_form_head(terms, written, "compatible") && tc_length(terms, written) == 2;
        if (compatible) written = tc_item(terms, written, 1);
        if (!tc_decode_proof_goal(terms, written, &goal) || (compatible && !goal.step))
            status = TC_DECIDED_DECLINED;
        else {
            if (compatible) goal.places = TC_COMPATIBLE_PLACES;
            TcTerm witness;
            ProofCitations citations = {.count = 1};
            status = check_goal(terms, presentation, how, &goal, scope, remaining, reading ? &witness : NULL,
                                reading && shared ? &citations : NULL);
            if (status == TC_DECIDED_ADMITTED && reading) {
                *reading = tc_close_proof_claim(terms, goal, scope, witness);
                if (shared && *reading) {
                    TcTerm head = tc_symbol(terms, "citations", 9);
                    TcTerm *items = citations.items ? citations.items : &head;
                    items[0] = head;
                    TcTerm graph[] = {tc_symbol(terms, "proof-graph", 11),
                                      tc_expression(terms, items, (uint32_t)citations.count), *reading};
                    *reading = tc_expression(terms, graph, 3);
                }
                if (!*reading) status = TC_DECIDED_NO_MEMORY;
            }
            free(citations.items);
        }
    }
    free(opened);
    return with_memory(terms, status);
}

static TcDecision answer_goal(TcTerms *terms, const ProgramView *presentation, const TcInterpretation *how,
                              TcGoal goal, uint64_t *remaining, FILE *out) {
    TcOpenScope scope = {0};
    if (tc_goal_listing(goal) && !goal.readback && !goal.witness)
        return write_endpoints(terms, presentation, how, goal, remaining, out);
    if (goal.target && !goal.witness && !goal.readback) {
        TcTerm claim;
        TcDecision status = find_proof(terms, presentation, how, goal, remaining, &claim);
        if (status != TC_DECIDED_ADMITTED) return status;
        tc_print(terms, observation_witness(terms, goal, claim), out);
        return fputc('\n', out) == EOF || ferror(out) ? TC_DECIDED_HOST_ERROR : TC_DECIDED_ADMITTED;
    }
    /* A proof names its equation instances even when the ordinary explorer
     * can use a normal form for a particular equational presentation. */
    if (goal.readback && (!goal.witness || !goal.target)) return TC_DECIDED_DECLINED;
    if (!goal.target) {
        ProgramView program = *presentation;
        program.cancellation = (TcCancellation){0};
        TcDecision status = tc_form_goal(terms, &program, &goal, scope, remaining);
        if (status != TC_DECIDED_ADMITTED) return status;
        if (goal.step || goal.witness) return TC_DECIDED_DECLINED;
        fputs("(canonical-value ", out);
        tc_print_spelling(terms, goal.source, goal.source_names, out);
        fputs(")\n", out);
        return ferror(out) ? TC_DECIDED_HOST_ERROR : TC_DECIDED_ADMITTED;
    }
    TcTerm witness;
    TcDecision status = check_goal(terms, presentation, how, &goal, scope, remaining,
                                  goal.readback ? &witness : NULL, NULL);
    if (status == TC_DECIDED_ADMITTED && goal.readback) {
        fputs(goal.places == TC_COMPATIBLE_PLACES ? "(compatible-reading " : "(proof-reading ", out);
        tc_print_spelling(terms, goal.source, goal.source_names, out);
        fputc(' ', out);
        tc_print_spelling(terms, goal.target, goal.target_names, out);
        fputc(' ', out);
        tc_print(terms, witness, out);
        fputs(")\n", out);
        if (ferror(out)) status = TC_DECIDED_HOST_ERROR;
    }
    return status;
}

TcDecision tc_prove_in_view(TcTerms *terms, const ProgramView *presentation, const TcInterpretation *how,
                            TcGoal goal, uint64_t *remaining, FILE *out) {
    return with_memory(terms, answer_goal(terms, presentation, how, goal, remaining, out));
}

/* The public observations and the explorer share the same frontier.
 * Taking an atom or testing a halt can distinguish equal presentations.
 * A tuple read can even make the equation depend on the state itself.
 * Only a purely contextual system may identify the whole class. */
static bool sees_presentation(const ProgramView *program, const TcInterpretation *how) {
    if (program->halts || (how->conditions && how->conditions->live)) return true;
    for (size_t i = 0; i < program->rules; ++i)
        if (!program->rule[i].contextual) return true;
    return false;
}

static TcContextMoves *state_answers(TcTerms *terms, const ProgramView *program,
                                     const TcInterpretation *how, TcGoal goal,
                                     const TcTerm *atoms, size_t count, uint64_t *remaining) {
    if (how->conditions && goal.sort)
        return how->conditions->answers(program, how, goal, atoms, count, remaining);
    TcContextMoves *answers = calloc(1, sizeof(*answers));
    if (!answers) return NULL;
    ProgramView selected = *program;
    selected.spelling = goal.source == program->displayed ? program->spelling : tc_spelling(terms, goal.source);
    answers->status = normal_presentation(terms, program, &goal.source, goal.sort, (TcOpenScope){0},
                                           &selected.spelling, remaining);
    if (answers->status != TC_DECIDED_ADMITTED) return answers;
    selected.displayed = goal.source;
    selected.question_input = goal.source;
    selected.question_output = goal.target;
    ProofSearch search = {0};
    ProofJoin join;
    answers->status = search_frontier(terms, &selected, how, goal, (TcOpenScope){0}, &search, &join, remaining);
    for (size_t i = 0; answers->status == TC_DECIDED_ADMITTED && i < search.count; ++i) {
        const ProofNode *node = &search.nodes[i];
        if (node->phase != answer_phase(goal)) continue;
        TcContextMove item = {.value = node->value, .sort = node->sort, .spelling = node->spelling};
        if (!tc_record_move(&answers, item, NULL)) answers->status = TC_DECIDED_NO_MEMORY;
    }
    proof_free(&search);
    return answers;
}

static TcDecision representative_at(TcTerms *terms, const ProgramView *program,
                                     const TcInterpretation *how, TcTerm source, TcTerm sort,
                                     TcTerm *value, TcSpelling *spelling, uint64_t *remaining) {
    ProgramView selected = *program;
    selected.displayed = source;
    selected.spelling = *spelling;
    TcGoal query = {.sort = sort, .source = source, .target_sort = sort};
    TcContextMoves *answers = state_answers(terms, &selected, how, query, NULL, 0, remaining);
    if (!answers) return TC_DECIDED_NO_MEMORY;
    TcDecision status = answers->status;
    if (status == TC_DECIDED_ADMITTED && answers->count) {
        const TcContextMove *chosen = answers->move;
        for (size_t i = 1; i < answers->count; ++i)
            if (tc_term_order(terms, answers->move[i].value, chosen->value) < 0) chosen = &answers->move[i];
        *value = chosen->value;
        *spelling = chosen->spelling;
    } else if (status == TC_DECIDED_ADMITTED || status == TC_DECIDED_DECLINED) status = TC_DECIDED_INTERRUPTED;
    tc_contextual_free(answers);
    return status;
}

/* A Transform continuation returns quoted code. Its arguments can
 * include functions of the surrounding frame and need not themselves
 * have an object sort. Inspect the operands and the quoted body below,
 * just as for other envelopes. Never relax a typed enclosing endpoint. */
static bool returns_code(const TcTerms *terms, TcTerm application) {
    uint32_t n = tc_length(terms, application);
    if (n < 3) return false;
    TcTerm body = tc_item(terms, application, 1);
    for (uint32_t i = 2; i < n; ++i) {
        if (tc_binder_tag(terms, body) != TC_BINDER_LAMBDA || tc_length(terms, body) != 2)
            return false;
        body = tc_item(terms, body, 1);
    }
    return tc_binder_tag(terms, body) == TC_BINDER_QUOTE;
}

/* An application may discard an operand. Check formation before any
 * contraction, including when a declaration itself is the result.
 * An ordinary envelope (a message or a quotation, for example) has no
 * object sort. Enter its closed subterms until a typed endpoint takes
 * over, with its own binder context. The same subterm needs only one
 * check, however many times it occurs in the enclosing syntax. */
TcDecision tc_check_applications(TcTerms *terms, const ProgramView *program,
                                  const TcInterpretation *how, TcTerm term, uint64_t *remaining) {
    /* A signature can give domains before the first stored rewrite
     * arrives. A collection result sort alone gives no such domain. */
    bool typed = program->object_signature || program->equations || how->conditions || tc_typed_rewrites(program);
    for (size_t i = 0; !typed && i < program->ports; ++i)
        typed = program->port[i].sort && tc_constructor(program, program->port[i].head);
    for (size_t i = 0; !typed && i < program->constructors; ++i)
        typed = program->constructor[i].dependent;
    if (!typed) return TC_DECIDED_ADMITTED;
    TcTermMemo seen = {0};
    TcTerm *stack = NULL;
    size_t depth = 0, capacity = 0;
    TcDecision status = TC_DECIDED_ADMITTED;
    for (;;) {
        TcDecision closed = tc_locally_closed(terms, term);
        if (closed == TC_DECIDED_NO_MEMORY) { status = closed; break; }
        bool application = tc_binder_tag(terms, term) == TC_BINDER_APPLY;
        TcTerm sort = closed == TC_DECIDED_ADMITTED ?
            tc_formation_sort(terms, program, term, NULL, 0, remaining) : 0;
        if (sort || (application && closed == TC_DECIDED_ADMITTED && !returns_code(terms, term))) {
            bool reduces;
            status = tc_endpoint_formation(terms, program, term, sort, (TcOpenScope){0}, &reduces, remaining);
            if (status != TC_DECIDED_ADMITTED) break;
        } else {
            /* In an open abstraction, a closed argument can still
             * disappear even though the body mentions a bound name. */
            for (uint32_t i = 0; i < tc_length(terms, term); ++i) {
                TcTerm child = tc_item(terms, term, i);
                if (!(terms->node[child].binder_flags & TC_INFO_HAS_APPLICATION) &&
                    !(application && i >= 2)) continue;
                if (tc_memo_get(&seen, child)) continue;
                if (!tc_memo_put(&seen, child, child) ||
                    !tc_push_u32(realloc, &stack, &depth, &capacity, child)) {
                    status = TC_DECIDED_NO_MEMORY;
                    break;
                }
            }
        }
        if (!depth || status != TC_DECIDED_ADMITTED) break;
        term = stack[--depth];
    }
    free(stack);
    free(seen.slots);
    return status;
}

TcDecision tc_equiv_representative(TcTerms *terms, const ProgramView *program,
                                    const TcInterpretation *how, TcTerm source, TcTerm *value,
                                    TcSpelling *spelling, uint64_t *remaining) {
    TcTerm sort = tc_formation_sort(terms, program, source, NULL, 0, remaining);
    bool choose = program->equations && !program->cancellation.outer && !sees_presentation(program, how);
    /* A pending application need not have a visible result constructor
     * until its operand has been checked and the redex contracted.
     * Use the same typed boundary for a state as for a proof question. */
    if ((program->equations || how->conditions || tc_typed_rewrites(program)) &&
        tc_ground(terms, source) && tc_has_binding(terms, source) &&
        (sort || tc_binder_tag(terms, source) == TC_BINDER_APPLY)) {
        *value = source;
        TcDecision status = normal_presentation(terms, program, value, sort, (TcOpenScope){0}, spelling, remaining);
        if (status != TC_DECIDED_ADMITTED || !choose) return status;
        source = *value;
        if (!sort) sort = tc_formation_sort(terms, program, source, NULL, 0, remaining);
    }
    if (!choose || (!sort && tc_passive_atom(terms, program, source)))
        return tc_normalize_presented(terms, source, false, program, value, spelling, remaining);
    return representative_at(terms, program, how, source, sort, value, spelling, remaining);
}

TcContextMoves *tc_state_reductions(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                    TcTerm source, TcTerm sort, const TcTerm *atoms, size_t count,
                                    uint64_t *remaining) {
    TcGoal query = {.sort = sort, .source = source, .step = true, .observation = TC_PROOF_OUTGOING};
    TcContextMoves *moves = state_answers(terms, program, how, query, atoms, count, remaining);
    if (!moves || !program->equations || program->cancellation.outer || sees_presentation(program, how))
        return moves;
    for (size_t i = 0; moves->status == TC_DECIDED_ADMITTED && i < moves->count; ++i) {
        TcContextMove *edge = &moves->move[i];
        moves->status = representative_at(terms, program, how, edge->value, edge->sort,
                                          &edge->value, &edge->spelling, remaining);
    }
    return moves;
}
