#include "activation.h"
#include "producer_dependencies.h"
#include "producer_reads.h"
#include "answer_index.h"
#include "condition_graph.h"
#include "term_canon.h"
#include "record_index.h"
#include "../support/support_v1.h"

/* Variant calls and their answer sets use the same insertion-ordered
 * relation. A hash is only a posting key. The term graph matcher decides
 * variants, including repeated variables and distinct numeric kinds. */
typedef struct PlTable Table;
/* The observation graph keeps the identity of a subgoal independently
 * of the answers that the evaluator may already have released. */
typedef struct {
    CettaProducerFootprint reads;
    Pred *predicate;
    Atom *goal;
    Table *owner; /* NULL when only the evidence for an abolished call survived */
    bool observed;
} CallReads;
typedef struct PlTableAddition {
    struct PlTableAddition *earlier;
    uint64_t before, after, birth;
} Addition;
typedef struct Watch {
    uint64_t revision; /* stable address used by the shared producer footprint */
    uint64_t scope;
    bool shared;
    uint64_t issued, forced;
    size_t bytes;
    Addition *added, *reserved;
    Pred *predicate;
    Atom *goal;
    struct Watch *next; /* other variants in this posting */
} Watch;
typedef struct {
    Atom *tuple;
    union {
        Table *table;
        Watch *watch;
        struct PlSupportNode *condition;
    };
    uint32_t next;
    bool waits, seen_before;
} Tuple;

/* An answer with delayed work is a single graph. Its variables are
 * shared by the visible tuple and everything waiting on them. A tag
 * outside the term keeps a user's (-)/2 distinct from this envelope. */
static Atom *tuple_value(const Tuple *row) {
    return row->waits ? row->tuple->expr.elems[1] : row->tuple;
}

static Atom *recalled(Pl *p, const Tuple *row) {
    return pl_restore_term(p, &(PlStoredTerm){row->tuple, row->waits});
}

typedef struct {
    CettaGsltU32IndexV1 index;
    Tuple *items;
    uint32_t count, capacity;
    bool general_keys;
} Relation;
/* Each store interns the variants it has read from a dynamic source.
 * The predicate sees all stores, including suspended workers. Ownership
 * runs in the other direction, so a dropped store can unlink its reads. */
typedef struct PlReadFamily {
    struct PlReadFamily *next, *sibling;
    struct PlTables *owner;
    uint64_t scope;
    bool pinned, shared;
    Pred *predicate;
    Relation calls;
    CettaGsltU32IndexV1 postings;
    unsigned column;
    bool linear;
} ReadFamily;

/* A whole-clause retry can rediscover an old input to a user fold.
 * The relevant coordinates are the ordered answers read from growing
 * tables on this branch, followed by the occurrence among proofs with
 * exactly these reads. Equal values are not proof identities. */
typedef struct PlFoldPath {
    size_t round, seen, delivered;
    struct PlFoldChildren *more;
} FoldPath;
typedef struct PlFoldChildren {
    CettaRecordIndex edges;
    FoldPath **paths;
    size_t capacity;
    struct PlFoldChildren *next;
} FoldChildren;
typedef struct {
    size_t round;
    FoldPath root;
    FoldChildren *children;
} FoldReads;

/* A subscription starts even when the source has no answers. Keep
 * the output, input pattern and any remaining goals in one renaming.
 * The part of the proof before this read has already run. */
typedef struct PlTransfer {
    struct PlTransfer *next;
    Atom *pair;
    Watch *source;
    CallReads *child;
    uint64_t since, series;
} Transfer;

/* A read of a table that still grows, with what is to be done for each of its answers. The
 * goals before it have run and do not run again: each such reader gets each answer once. */
typedef struct {
    struct PlSupportNode *node; /* or NULL if a group ends here that begins at START */
    bool given, negative;       /* with an instance among the parts of the state */
    uint32_t start;
} Met;
typedef struct PlReading {
    Table *source, *target;
    /* $delivery(Answer, Call, Rest, ...) with an instance of each condition that was met, whose
     * variables are its own. If something waits for them, it is a pair with that. */
    Atom *state;
    Met *met;
    uint32_t seen, conditions;
    bool waiting, waits;
    bool direct; /* what it would give is there already, see direct_feedback */
    struct PlReading *also, *later; /* of the same source, and in the queue of the target */
} Reading;

typedef struct PlObserver {
    struct PlObserver *next;
    Table *target;
    Atom *state;
} Observer;

/* Counters describe the logical call across replacement of its result.
 * The answer allocation, in contrast, belongs to one stored revision. */
typedef struct {
    uint64_t calls, duplicates, invalidated, reevaluated, waits, deadlocks;
} TableCounts;

typedef enum { NO_FEEDBACK, CLOSED_FEEDBACK, INTEGER_FEEDBACK, LIST_FEEDBACK } Feedback;

struct PlTable {
    Pred *predicate;
    uint64_t scope;
    Table *writer, *blocked;
    PlWaiters readers;
    bool shared, orphan, needed, personal;
    CettaProducerFootprint *reads;
    CettaProducerReads recorded; /* distinct direct reads during evaluation */
    uint32_t slot, rank; /* persistent call ordinal and temporary component position */
    Relation answers;
    CettaAnswerIndex *latest;
    CettaAnswerStorage *storage;
    struct PlTableJoin *join;
    PlStoredTerm worker; /* call and supplied producer share their variables */
    FoldReads *fold;
    Transfer *transfers;
    bool restart_body, separate_answer;
    /* The readers of this table, and those of its own reads that have something new. If one of
     * its reads cannot be continued apart, all of its clauses run again in the next round. */
    Reading *readings, *arrivals, *last_arrival;
    bool started, runs_again;
    bool whole; /* a reader gets all candidates each time */
    Table *pending, *previous;
    Table *before_edit;
    uint32_t savepoint;
    struct PlSupportNode *presence;
    bool queued, abandoned, retire, certain, inputs;
    bool contested, read_values;
    bool round_closed, growing_inputs, guarded_values;
    bool limited, remainder;
    uint64_t reported_scc;
    Feedback feedback;
    Observer *waiting, *last;
    /* A single pure self-read consumes an append-only prefix each round. */
    bool linear;
    uint32_t consumed;
    uint64_t id, interpretation;
    uint64_t series; /* first version of an unbroken answer prefix */
    uint64_t updated_from; /* one plus the old handle for a watched insertion */
    TableCounts counts;
    size_t bytes;
    bool stale;
};

typedef struct PlTables {
    CettaAnswerStorage *storage;
    Relation calls;
    ReadFamily *sources;
    CettaRecordIndex handles;
    CettaProducerDependencies residuals;
    PlTableRun *run; /* address of the active turn, stable across handoff */
    uint32_t abandoned, building;
    size_t dropped;
    bool orphans;
} Tables;

/* The finishing alternative pins this frame. Its parent resumes only
 * after the child has exhausted the clauses of its first round. */
typedef struct PlProducer {
    struct PlProducer *parent;
    Table *requested, *current, *resuming;
    size_t depth, condition_base;
    Table *restart_after;
    bool conditional, forwarded, negative;
} Producer;

/* What the present producer does has at least so many choices. */
size_t pl_producer_depth(const Pl *p) {
    return p->run.producer->depth;
}

/* The bytes of the tables that all threads share, or of the thread's own ones. */
size_t pl_table_space(const Pl *p, bool shared) {
    size_t bytes = 0;
    for (uint32_t i = 0; p->tables && i < p->tables->calls.count; ++i) {
        const Table *e = p->tables->calls.items[i].table;
        if (e->shared ? shared : !shared && e->scope == p->owned.scope)
            bytes += e->bytes;
    }
    return bytes;
}
static bool accessible(const Pl *p, const Table *e) {
    if (e->orphan)
        return false;
    if (e->shared)
        return !(p->journal.depth && (e->predicate->kept & PL_CURRENT));
    return e->scope == p->owned.scope && (!e->personal || p->journal.depth);
}

/* Each conditional answer is a disjunction of justifications. A positive
 * premise needs this answer. A negative premise needs the entire called
 * variant to be empty, including answers that have yet to be found. */
typedef struct PlSupportNode Node;
typedef struct {
    Node *node;
    uint32_t argument; /* slot in instances, or zero for a fresh copy */
    bool negative;
} Premise;
typedef struct Proof {
    struct Proof *next;
    Atom *instances; /* head and open positive goals, sharing variables */
    uint32_t count;
    bool separate; /* the open positive goals use independent private variables */
    Premise body[];
} Proof;

/* A completed fold can have many results with overlapping derivations.
 * The reduced conditions of one key share this immutable decision order.
 * Each test names an actual premise, independent of any selected result. */
typedef struct {
    Node *test;
    Atom *instance; /* a premise closed by a later binding of this proof */
    CettaCondition no, yes;
} Branch;
typedef struct {
    size_t count, exhaustive;
    bool indexed;
    Branch steps[];
} Guards;

struct PlSupportNode {
    Table *owner;
    Atom *goal;
    Proof *proofs;
    struct PlSupportNode *earlier; /* preferred open outcomes of the same key */
    uint32_t vertex;  /* local to one evaluation of the signed graph */
    SupportTruth truth;
    Guards *guards;
    CettaCondition root;
    bool positional;
};

/* For an attributed input the projection includes variables reachable
 * only from its attributes. Joining this projection to the caller restores
 * bindings learned through get_attr/3 as well as ordinary arguments. */
static Atom *visible_call(const Table *e, Atom *projection) {
    return e->inputs ? projection->expr.elems[1] : projection;
}

static Atom *stored_head(Pl *p, Table *e, Tuple *row) {
    Atom *projection = tuple_value(row);
    if (e->inputs && atom_is_rational_value(projection)) {
        projection = term_graph_open_compound(&e->storage->arena, projection, p->lists);
        if (!projection) pl_exhausted();
    }
    return visible_call(e, projection);
}

static Node *support_node(Table *e, Atom *goal) {
    Node *node = pl_alloc(&e->storage->arena, sizeof(*node));
    node->owner = e;
    node->goal = goal;
    return node;
}

static Proof *new_proof(Node *node, size_t count) {
    if (count > UINT32_MAX || count > (SIZE_MAX - sizeof(Proof)) / sizeof(Premise))
        pl_exhausted();
    Proof *proof = pl_raw(&node->owner->storage->arena, sizeof(*proof) + count * sizeof(Premise));
    *proof = (Proof){.count = count};
    return proof;
}

static bool require(Pl *p, Node *node, Atom *instance, bool negative) {
    PlCondition condition = {.node = node, .instance = instance, .negative = negative};
    PUSH(p->run.conditions, p->run.conditioned, p->run.condition_room, condition);
    cetta_answer_storage_retain(node->owner->storage);
    return true;
}

/* The conditions from START on are a group of their own. */
static void end_group(Pl *p, size_t start) {
    PUSH(p->run.conditions, p->run.conditioned, p->run.condition_room,
         ((PlCondition){.start = start}));
}

void pl_drop_conditions(Pl *p, size_t keep) {
    while (p->run.conditioned > keep) {
        PlCondition *item = &p->run.conditions[--p->run.conditioned];
        if (item->node)
            cetta_answer_storage_release(item->node->owner->storage);
    }
}

/* Conditions accumulate newest first. Returning from a nested
 * call_delays/2 appends the nested conjunction after its caller's
 * conditions. A closing marker describes that concatenation without
 * rearranging any prefix still needed by a retry. */
static PlCondition *condition_suffix(Pl *p, size_t base, size_t *count) {
    PlCondition *log = p->run.conditions;
    size_t end = p->run.conditioned, n = end - base;
    *count = n;
    if (!n) return NULL;
    size_t groups = 0;
    for (size_t i = base; i < end; ++i)
        if (!log[i].node) ++groups;
    if (!groups) return log + base;
    typedef struct { size_t first, end; } Range;
    Range *later = pl_raw(&p->scratch, groups * sizeof(*later));
    PlCondition *items = pl_raw(&p->scratch, (n - groups) * sizeof(*items));
    size_t depth = 0;
    *count = n - groups;
    size_t at = *count;
    for (;;) {
        while (end > base) {
            PlCondition *item = &log[--end];
            if (item->node)
                items[--at] = *item;
            else if (item->start > base && item->start < end) {
                later[depth++] = (Range){item->start, end};
                end = item->start;
            }
        }
        if (!depth) return items;
        Range next = later[--depth];
        base = next.first;
        end = next.end;
    }
}

static size_t variable_count(Pl *p, Atom *term) {
    if (!atom_has_vars(term))
        return 0;
    CettaVarMap variables;
    if (term_graph_compound_variables(term, p->run.scan->constructors, &variables) !=
        CETTA_TERM_MATCH_OK)
        pl_exhausted();
    size_t count = variables.len;
    cetta_var_map_free(&variables);
    return count;
}

/* The variables of the whole graph form the union of the supports
 * of its fields. Subtracting each distinct field count uses it up
 * exactly when no variable belongs to two fields. Repeated occurrences
 * inside one question still denote a single variable. */
static bool private_questions(Pl *p, Atom *frame, Atom *const *goals) {
    size_t left = variable_count(p, frame);
    frame = pl_open_term(p->run.scan, frame);
    for (CettaExprIndex i = 1; i < frame->expr.len; ++i) {
        size_t used = variable_count(p, frame->expr.elems[i]);
        if (used > left ||
            (i > 1 && used && pl_waits(p) && pl_waiting_for(p, goals[i-1])))
            return false;
        left -= used;
    }
    return left == 0;
}

/* Capture only the suffix since entry. In particular a conditional call
 * followed by a new producer must not make all of its answers conditional. */
static void justify(Pl *p, Table *e, Tuple *row, Atom *head, Atom *original, bool fresh) {
    size_t base = p->run.producer->condition_base;
    size_t count = p->run.conditioned - base;
    if (!count) {
        e->certain = true;
        if (row->condition) {
            /* Previously published dependents still name this node. */
            row->condition->truth = SUPPORT_TRUE;
            row->condition->proofs = NULL;
            row->condition = NULL;
        }
        return;
    }
    if (fresh)
        row->condition = support_node(e, stored_head(p, e, row));
    Node *node = row->condition;
    if (!node)
        return;
    p->run.producer->conditional = true;
    if (count >= UINT32_MAX)
        pl_exhausted();
    ArenaMark mark = arena_mark(&p->scratch);
    PlCondition *conditions = condition_suffix(p, base, &count);
    /* Copy the head and all live specializations together. A negative
     * variable is local to the existential test and cannot bind the caller. */
    Atom *instances = NULL;
    bool separate = false;
    unsigned open = 0;
    for (size_t i = 0; i < count; ++i)
        if (conditions[i].instance) ++open;
    if (open) {
        Atom **parts = pl_raw(&p->scratch, (open + 1) * sizeof(*parts));
        parts[0] = head;
        for (size_t i = count, j = 1; i; --i)
            if (conditions[i-1].instance) parts[j++] = conditions[i-1].instance;
        instances = pl_ordered_image(p, pl_term_of(p, "$instances", parts, open + 1));
        if (e->join && atom_has_vars(instances)) {
            /* The join receives its own copy of the output. Check
             * independence before that copy splits any aliases. */
            Atom *joint = instances;
            if (original != head) {
                parts[0] = original;
                joint = pl_ordered_image(p, pl_term_of(p, "$instances", parts, open + 1));
            }
            separate = private_questions(p, joint, parts);
        }
    }
    /* A producer may be run more than once for the same answer. */
    for (Proof *q = node->proofs; q; q = q->next) {
        if (q->count != count || !!instances != !!q->instances || q->separate != separate)
            continue;
        size_t j = 0;
        for (; j < count; ++j) {
            PlCondition *c = &conditions[count - j - 1];
            if (q->body[j].node != c->node || q->body[j].negative != c->negative ||
                !!q->body[j].argument != !!c->instance)
                break;
        }
        if (j == count && (!instances || pl_variant(p, instances, q->instances))) {
            arena_reset(&p->scratch, mark);
            return;
        }
    }
    Proof *q = new_proof(node, count);
    q->separate = separate;
    if (instances && !(q->instances = atom_deep_copy(&e->storage->arena, instances)))
        pl_exhausted();
    unsigned k = 1;
    for (size_t i = 0; i < count; ++i) {
        PlCondition *c = &conditions[count-i-1];
        q->body[i] = (Premise){c->node, c->instance ? k++ : 0, c->negative};
    }
    q->next = node->proofs;
    node->proofs = q;
    arena_reset(&p->scratch, mark);
}

/* Once the variant is closed to new rows, its existence is the union
 * of those rows. This auxiliary node is transparent on readback. */
static void close_existence(Table *e) {
    Node *node = e->presence;
    if (e->certain || !e->answers.count) {
        node->truth = e->certain ? SUPPORT_TRUE : SUPPORT_FALSE;
        return;
    }
    Proof *proofs = NULL;
    for (size_t i = e->answers.count; i; --i) {
        Proof *q = new_proof(node, 1);
        q->body[0] = (Premise){.node = e->answers.items[i-1].condition};
        q->next = proofs;
        proofs = q;
    }
    node->proofs = proofs;
}

static bool negative_call(Pl *p, Table *e) {
    Tables *s = p->tables;
    if (e->certain)
        return false;
    bool open = e->rank != UINT32_MAX;
    if (!open && !e->answers.count)
        return true;
    if (!e->presence) {
        Node *node = support_node(e, tuple_value(&s->calls.items[e->slot]));
        if (open)
            p->run.producer->conditional = true;
        e->presence = node;
    }
    return require(p, e->presence, NULL, true);
}

/* Number only this group. A premise in a completed group is already
 * settled. An unresolved external premise has the same bounds as a
 * single independent open atom, in either polarity. Keep the actual
 * nodes for explanations, so no information is lost on readback. */
typedef struct {
    Node **nodes;
    size_t count, capacity;
    uint32_t negatives, width;
    bool external;
} Evaluation;

static void number_node(Evaluation *work, Node *node) {
    if (!node || node->truth != SUPPORT_UNDECIDED)
        return;
    if (work->count >= UINT32_MAX-1)
        pl_exhausted();
    PUSH_TEMP(work->nodes, work->count, work->capacity, node);
    node->vertex = (uint32_t)work->count;
}

/* If every outcome of a total selection implies the same answer,
 * the test has succeeded without asking which value won. Justify
 * interns repeated proofs. Count only distinct, unqualified,
 * single-premise proofs for this one family of disjoint outcomes. */
static void cover_outcomes(Pl *p, Node *node) {
    if (!node->proofs || !node->proofs->next)
        return;
    PlMap counts = {0};
    for (const Proof *q = node->proofs; q; q = q->next) {
        if (q->count != 1 || q->body[0].negative || q->body[0].argument)
            continue;
        const Guards *g = q->body[0].node->guards;
        if (!g || !g->exhaustive)
            continue;
        void **slot = pl_entry(p, &counts, g, NULL);
        if (!*slot)
            *slot = pl_alloc(&p->scratch, sizeof(size_t));
        if (++*(size_t *)*slot == g->exhaustive) {
            node->proofs = new_proof(node, 0);
            return;
        }
    }
}

/* A closed set of contributions can still depend on the absence of
 * another member of this component. Put its decision graph into the
 * same signed system as the consumer. Each polarity has a separate
 * equation, with negation only on original questions. All rows of a
 * key share these temporary vertices. */
static void number_guard(Pl *p, Evaluation *work, PlMap *compiled, Node *row) {
    Guards *g = row->guards;
    void **at = pl_entry(p, compiled, g, NULL);
    Node *refs = *at;
    if (!refs) {
        size_t count = (g->count + 1) * 2;
        if (count > UINT32_MAX || count > SIZE_MAX / sizeof(*refs))
            pl_exhausted();
        *at = refs = pl_alloc(&p->scratch, count * sizeof(*refs));
        for (size_t i = 2; i < count; ++i) {
            const Branch *b = &g->steps[(i >> 1) - 1];
            number_node(work, &refs[i]);
            for (unsigned sign = 0; sign < 2; ++sign) {
                CettaCondition child = (sign ? b->no : b->yes) ^ (i & 1);
                if (child == CETTA_NEVER)
                    continue;
                uint32_t n = child == CETTA_ALWAYS ? 1 : 2;
                Proof *q = pl_alloc(&p->scratch, sizeof(*q) + n * sizeof(Premise));
                q->count = n;
                q->body[0] = (Premise){.node = b->test, .negative = sign != 0};
                if (n == 2)
                    q->body[1] = (Premise){.node = &refs[child]};
                q->next = refs[i].proofs;
                refs[i].proofs = q;
            }
        }
    }
    row->vertex = refs[row->root].vertex;
}

/* Delete a justification only on a decisive contradiction. Delete a
 * premise only on decisive evidence for it. */
static void simplify(Node *node) {
    if (node->truth != SUPPORT_UNDECIDED) {
        node->proofs = NULL;
        return;
    }
    Proof **link = &node->proofs;
    while (*link) {
        Proof *q = *link;
        uint32_t j = 0, i = 0;
        for (; i < q->count; ++i) {
            Premise x = q->body[i];
            if (x.node->truth == SUPPORT_UNDECIDED)
                q->body[j++] = x;
            else if ((x.node->truth == SUPPORT_TRUE) == x.negative)
                break;
        }
        if (i < q->count)
            *link = q->next;
        else {
            q->count = j;
            link = &q->next;
        }
    }
}

static bool evaluate(const Evaluation *work, SupportGraph *graph, SupportGuard *guards,
                     uint32_t *body, SupportTruth *out) {
    if (!graph)
        return false;
    uint32_t count = 0;
    if (work->external) {
        uint32_t id = support_add(graph, 0, NULL, 0);
        if (id == UINT32_MAX) return false;
        guards[count++] = (SupportGuard){id, 0};
    }
    for (size_t i = 0; i < work->count; ++i) {
        Node *node = work->nodes[i];
        for (const Proof *q = node->proofs; q; q = q->next) {
            uint32_t n = 0;
            for (uint32_t j = 0; j < q->count; ++j)
                if (!q->body[j].negative)
                    body[n++] = q->body[j].node->vertex;
            uint32_t id = support_add(graph, node->vertex, body, n);
            if (id == UINT32_MAX) return false;
            for (uint32_t j = 0; j < q->count; ++j)
                if (q->body[j].negative)
                    guards[count++] = (SupportGuard){id, q->body[j].node->vertex};
        }
    }
    return support_well_founded(graph, guards, count, out);
}

/* Compaction changes ordinals. Keep handles stable until the call is
 * abolished. A fresh call of the same variant gets its own identity.
 * Subject only to a successful publication, new handles are consecutive. */
static void publish_handles(Tables *s) {
    for (uint32_t i = s->handles.count; i < s->calls.count; ++i)
        if (cetta_record_append(&s->handles, s->calls.items[i].table->id) !=
            CETTA_GSLT_U32_INDEX_INSERTED_V1)
            pl_exhausted();
}

static Table *by_id(Tables *s, uint64_t id) {
    uint32_t i;
    if (!s || !cetta_record_find(&s->handles, id, &i))
        return NULL;
    Table *e = s->calls.items[i].table;
    return e->abandoned ? NULL : e;
}

/* A consumer can outlive the storage that issued its answer. This
 * checks logical lifetime independently of the physical storage loan. */
static bool current_condition(Tables *s, const Node *node) {
    const Table *e = node->owner;
    return s && (s->storage == e->storage ? !e->abandoned : by_id(s, e->id) != NULL);
}

/* Only surviving open premises require their producers to remain
 * available. An unconditional answer no longer depends on a proof
 * that used to be conditional. */
static void record_conditions(Tables *s, Table *e) {
    for (uint32_t i = 0; i < e->answers.count; ++i) {
        const Node *node = e->answers.items[i].condition;
        if (!node) continue;
        Guards *conditions = node->guards;
        if (conditions && !conditions->indexed) {
            for (size_t j = 0; j < conditions->count; ++j) {
                Table *source = conditions->steps[j].test->owner;
                if (source != e && !cetta_producer_dependencies_link(&s->residuals,
                                                                     e->slot, source->slot))
                    pl_exhausted();
            }
            conditions->indexed = true;
        }
        for (const Proof *q = node->proofs; q; q = q->next) {
            for (uint32_t j = 0; j < q->count; ++j) {
                Table *source = q->body[j].node->owner;
                if (source != e && !cetta_producer_dependencies_link(&s->residuals,
                                                                     e->slot, source->slot))
                    pl_exhausted();
            }
        }
    }
}

static void settle(Table *);
static bool select_candidates(Pl *, Table *, bool);

static bool resolve_conditions(Pl *p, Tables *s, uint32_t first) {
    Evaluation work = {0};
    ArenaMark temporary = arena_mark(&p->scratch);
    PlMap compiled = {0};
    for (size_t rank = first; rank < s->run->open.length; ++rank) {
        Table *e = s->calls.items[s->run->open.items[rank].entry].table;
        if (e->abandoned) continue;
        if (e->presence) {
            close_existence(e);
            number_node(&work, e->presence);
        }
        for (uint32_t j = 0; j < e->answers.count; ++j) {
            Node *node = e->answers.items[j].condition;
            if (node && node->guards)
                number_guard(p, &work, &compiled, node);
            else if (node) {
                cover_outcomes(p, node);
                number_node(&work, node);
            }
        }
    }
    for (size_t i = 0; i < work.count; ++i) {
        Node *node = work.nodes[i];
        simplify(node);
        for (Proof *q = node->proofs; q; q = q->next) {
            if (q->count > work.width) work.width = q->count;
            for (uint32_t j = 0; j < q->count; ++j) {
                if (!q->body[j].node->vertex) work.external = true;
                if (q->body[j].negative && ++work.negatives == UINT32_MAX)
                    pl_exhausted();
            }
        }
    }
    if (work.count) {
        ArenaMark mark = arena_mark(&p->scratch);
        SupportGuard *guards = pl_raw(&p->scratch, (work.negatives + 1) * sizeof(*guards));
        uint32_t *body = work.width ? pl_raw(&p->scratch, work.width * sizeof(*body)) : NULL;
        SupportTruth *out = pl_raw(&p->scratch, (work.count + 1) * sizeof(*out));
        SupportGraph *graph = support_new((uint32_t)work.count + 1);
        bool ok = evaluate(&work, graph, guards, body, out);
        support_free(graph);
        if (!ok) pl_exhausted();
        for (size_t i = 0; i < work.count; ++i) {
            Node *node = work.nodes[i];
            node->truth = out[node->vertex];
            node->vertex = 0;
        }
        if (compiled.len)
            for (size_t rank = first; rank < s->run->open.length; ++rank) {
                Table *e = s->calls.items[s->run->open.items[rank].entry].table;
                for (uint32_t j = 0; j < e->answers.count; ++j) {
                    Node *node = e->answers.items[j].condition;
                    if (node && node->guards && node->vertex) {
                        node->truth = out[node->vertex];
                        node->vertex = 0;
                    }
                }
            }
        arena_reset(&p->scratch, mark);
        for (size_t i = 0; i < work.count; ++i)
            simplify(work.nodes[i]);
    }
    pl_drop(work.nodes);
    arena_reset(&p->scratch, temporary);
    for (size_t rank = first; rank < s->run->open.length; ++rank) {
        Table *e = s->calls.items[s->run->open.items[rank].entry].table;
        if (e->abandoned) continue;
        if (e->latest) {
            if (e->contested && !select_candidates(p, e, false))
                return false;
            settle(e);
        }
        uint32_t n = 0;
        for (uint32_t j = 0; j < e->answers.count; ++j) {
            Tuple row = e->answers.items[j];
            if (row.condition) {
                if (row.condition->truth == SUPPORT_FALSE) continue;
                if (row.condition->truth == SUPPORT_TRUE) {
                    row.condition = NULL;
                    e->certain = true;
                }
            }
            e->answers.items[n++] = row;
        }
        e->answers.count = n;
        if (e->presence) e->presence->proofs = NULL;
        record_conditions(s, e);
    }
    return true;
}

static void release_fold(Table *e) {
    if (!e->fold)
        return;
    for (FoldChildren *c = e->fold->children; c; c = c->next) {
        cetta_record_index_free(&c->edges);
        free(c->paths);
    }
    e->fold = NULL;
}

size_t pl_table_run_bytes(const PlTableRun *r) {
    return cetta_producer_dependencies_bytes(&r->dependencies) +
           r->open.capacity * sizeof(*r->open.items);
}
size_t pl_tables_bytes(const Tables *s) {
    if (!s)
        return 0;
    size_t bytes = sizeof(*s) +
                   cetta_gslt_u32_index_bytes_v1(&s->calls.index) +
                   cetta_producer_dependencies_bytes(&s->residuals) +
                   cetta_u64_index_bytes(&s->handles.extra);
    if (s->storage) {
        CettaAnswerStorageUsage usage;
        if (!cetta_answer_storage_account_usage(s->storage->account, &usage))
            return SIZE_MAX;
        bytes += usage.control_bytes + usage.arena_live_bytes;
    }
    for (const ReadFamily *r = s->sources; r; r = r->next)
        bytes += cetta_gslt_u32_index_bytes_v1(&r->calls.index) +
                 cetta_gslt_u32_index_bytes_v1(&r->postings);
    for (uint32_t i = 0; i < s->calls.count; ++i) {
        const Table *e = s->calls.items[i].table;
        bytes += cetta_gslt_u32_index_bytes_v1(&e->answers.index) +
                 cetta_producer_reads_bytes(&e->recorded);
        if (e->fold)
            for (const FoldChildren *c = e->fold->children; c; c = c->next)
                bytes += cetta_u64_index_bytes(&c->edges.extra) + c->capacity * sizeof(*c->paths);
    }
    return bytes;
}

static void release_tables(Tables *s) {
    if (!s)
        return;
    for (ReadFamily *r = s->sources; r; r = r->next) {
        ReadFamily **link = &r->predicate->readers;
        while (*link != r)
            link = &(*link)->sibling;
        *link = r->sibling;
        cetta_gslt_u32_index_free_v1(&r->calls.index);
        cetta_gslt_u32_index_free_v1(&r->postings);
    }
    for (uint32_t i = 0; i < s->calls.count; ++i) {
        Table *e = s->calls.items[i].table;
        cetta_gslt_u32_index_free_v1(&e->answers.index);
        cetta_producer_reads_free(&e->recorded);
        release_fold(e);
    }
    cetta_gslt_u32_index_free_v1(&s->calls.index);
    cetta_record_index_free(&s->handles);
    cetta_producer_dependencies_free(&s->residuals);
    if (s->storage)
        cetta_answer_storage_release(s->storage);
    free(s);
}

static void discard_tables(Pl *p) {
    release_tables(p->tables);
    p->tables = NULL;
}

static Tables *repack(Pl *, Tables *);
static void release_orphans(Tables *);

/* An explicit collection has no size threshold. An open component
 * or a private edit still owns the older observations. */
bool pl_collect_tables(Pl *p, const PlCall *call) {
    Tables *s = p->tables;
    if (s && s->abandoned && !s->building && !p->transactions) {
        if (s->orphans)
            release_orphans(s);
        if (s->abandoned == s->calls.count)
            discard_tables(p);
        else
            p->tables = repack(p, s);
    }
    return meet(p, call->args[0], pl_integer_atom(p, p->tables ? p->tables->calls.count : 0));
}

static Tables *tables(Pl *p) {
    Tables *old = p->tables;
    if (old && old->abandoned && !old->building && !p->transactions) {
        if (old->abandoned == old->calls.count)
            discard_tables(p);
        else if (old->abandoned >= old->calls.count - old->abandoned ||
                 old->dropped >= old->storage->arena.live_bytes / 2) {
            if (old->orphans)
                release_orphans(old);
            p->tables = repack(p, old);
        }
    }
    if (!p->tables) {
        p->tables = calloc(1, sizeof(*p->tables));
        if (!p->tables)
            pl_exhausted();
        p->tables->run = &p->table_run;
        cetta_producer_dependencies_init(&p->tables->residuals);
    }
    Tables *s = p->tables;
    if (!s->storage) {
        CettaAnswerStorageAccount *owner = NULL;
        s->storage = cetta_answer_storage_new(&owner);
        cetta_answer_storage_account_release(owner);
        if (!s->storage)
            pl_exhausted();
        arena_set_block_growth(&s->storage->arena, 512);
    }
    return s;
}

/* Abolishing a table also withdraws answers whose open justifications
 * refer to it. Traverse incoming edges iteratively without allocating,
 * including while unwinding a refused request. */
typedef struct {
    Tables *tables;
    Table *pending;
} Withdrawal;

static bool withdraw(void *ctx, size_t index) {
    Withdrawal *w = ctx;
    Table *e = w->tables->calls.items[index].table;
    if (!e->abandoned) {
        e->abandoned = true;
        w->tables->abandoned++;
        cetta_gslt_u32_index_free_v1(&e->answers.index);
        if (!e->writer) {
            e->pending = w->pending;
            w->pending = e;
        }
    }
    return true;
}

static void abandon(Tables *s, Table *e) {
    Withdrawal w = {s, NULL};
    withdraw(&w, e->slot);
    if (e->writer)
        cetta_producer_dependencies_retire(&s->residuals, e->slot);
    while (w.pending) {
        Table *x = w.pending;
        w.pending = x->pending;
        cetta_producer_dependencies_readers(&s->residuals, x->slot, withdraw, &w);
        cetta_producer_dependencies_retire(&s->residuals, x->slot);
    }
}

/* Private premises may still justify a published conditional answer.
 * Keep exactly the portion of the residual graph reached from live
 * tables. Detached premises have no callable name in any new turn. */
static bool needed_reader(void *context, size_t index) {
    Tables *s = context;
    Table *e = s->calls.items[index].table;
    return e->abandoned || (e->orphan && !e->needed);
}

static void release_orphans(Tables *s) {
    bool changed;
    for (uint32_t i = 0; i < s->calls.count; ++i)
        s->calls.items[i].table->needed = false;
    do {
        changed = false;
        for (uint32_t i = 0; i < s->calls.count; ++i) {
            Table *e = s->calls.items[i].table;
            if (e->orphan && !e->abandoned && !e->needed &&
                !cetta_producer_dependencies_readers(&s->residuals, i, needed_reader, s))
                changed = e->needed = true;
        }
    } while (changed);
    s->orphans = false;
    for (uint32_t i = 0; i < s->calls.count; ++i) {
        Table *e = s->calls.items[i].table;
        if (e->orphan && !e->abandoned) {
            if (e->needed)
                s->orphans = true;
            else
                abandon(s, e);
        }
    }
}

void pl_leave_tables(Pl *p) {
    PlTableRun *run = &p->table_run;
    cetta_producer_stack_free(&run->open);
    cetta_producer_dependencies_free(&run->dependencies);
    Tables *s = p->tables;
    if (!p->caller) {
        discard_tables(p);
        return;
    }
    if (s && p->owned.scope && run->produced) {
        for (uint32_t i = 0; i < s->calls.count; ++i) {
            Table *e = s->calls.items[i].table;
            if (!e->shared && e->scope == p->owned.scope)
                e->orphan = true;
        }
        release_orphans(s);
    }
}

/* Completed answers can be withdrawn immediately. Recursive reads of
 * the open component still need the same growing relation until it
 * closes. A call first made after the clear has its own lifetime. */
bool pl_tables_clear(Pl *p) {
    if (!p->tables)
        return true;
    if (!p->tables->building && !p->transactions && !p->caller && !p->tasks && !p->groups) {
        discard_tables(p);
        return true;
    }
    Tables *s = p->tables;
    for (uint32_t i = 0; i < s->calls.count; ++i) {
        Table *e = s->calls.items[i].table;
        if (e->abandoned || !accessible(p, e))
            continue;
        if (e->rank == UINT32_MAX)
            abandon(s, e);
        else
            e->retire = true;
    }
    return true;
}

/* Scheduling edges last for one round. Evidence for reusing an answer
 * lasts for the result, including reads before a retry or a failed goal.
 * Only direct reads belong to this producer. A caller that reads two
 * tables does not make either one depend on the other. */
static bool is_current(const Table *e) {
    return e->predicate->kept & PL_CURRENT;
}
static bool validated(Pl *p, Table *e) {
    bool current = cetta_producer_footprint_current(e->reads, p->generation);
    if (!current && !e->stale)
        ++e->counts.invalidated;
    e->stale = !current;
    return current;
}
static CettaProducerFootprint *footprint(Tables *s, Table *e) {
    if (!e->reads) {
        CallReads *node = pl_alloc(&s->storage->arena, sizeof(*node));
        node->predicate = e->predicate;
        node->owner = e;
        node->goal = tuple_value(&s->calls.items[e->slot]);
        e->reads = &node->reads;
    }
    return e->reads;
}
static void record_read(Tables *s, Table *e, const void *key, CettaProducerObservation read) {
    Arena *pool = &s->storage->arena;
    /* Capture each identity once. The observation retains its first
     * revision, so any later change will prevent reuse. */
    size_t before = e->recorded.length;
    if (!before)
        cetta_producer_reads_begin(&e->recorded);
    cetta_producer_reads_observe(&e->recorded, (uintptr_t)key, 0);
    if (!e->recorded.coherent)
        pl_exhausted();
    if (e->recorded.length == before)
        return;
    CettaProducerFootprint *set = footprint(s, e);
    CettaProducerObservation *edge = pl_raw(pool, sizeof(*edge));
    if (!read.revision)
        ((CallReads *)read.producer)->observed = true;
    read.next = set->first;
    *edge = read;
    set->first = edge;
}
static Watch *subscribe(Pl *, Tables *, Pred *, Atom *, uint64_t, uint64_t, bool);

/* Whether goals wait for a variable of TERM. What waits elsewhere is no matter here. */
static bool waits_within(Pl *p, Atom *term) {
    return p->run.delays.service && pl_with_waiting(p, term, NULL);
}
static int by_number(const void *left, const void *right) {
    uint64_t a = (*(Atom *const *)left)->var_id.base, b = (*(Atom *const *)right)->var_id.base;
    return (a > b) - (a < b);
}
/* The STATE of a branch that goes on elsewhere, with variables before it from the oldest on. Of two
 * that something waits for, the younger will refer to the older. And where arguments can be
 * assigned, no variable is one of them, so that an assignment does not change it. */
static Atom *branch_apart(Pl *p, const PlRest *rest, Atom *state, Atom *waits) {
    if (pl_assigns(p)) {
        PlFrame *f = pl_variable_frame(p->run.scan, pl_ordered_image(p, state));
        if (f->count)
            qsort(f->slots, f->count, sizeof(*f->slots), by_number);
        return pl_term(p, "$branch", pl_atom_list(p, f->slots, f->count, NULL), state);
    }
    if (!waits && !rest->waits)
        return state;
    CettaVarMap on = {0};
    PlVarScope scope;
    pl_guard_vars(&scope, &on);
    if (waits)
        pl_waited_variables(p, waits, true, &on);
    if (rest->waits)
        pl_waited_variables(p, rest->waits, true, &on);
    Atom **ages = pl_raw(&p->scratch, on.len * sizeof(*ages));
    for (uint32_t i = 0; i < on.len; ++i)
        ages[i] = on.items[i].mapped_var;
    Atom *list = pl_atom_list(p, ages, on.len, NULL);
    pl_close_vars(&scope);
    return pl_term(p, "$branch", list, state);
}
static Atom *branch_again(Pl *p, Atom *stored) {
    Atom *state = pl_open_term(p->run.scan, pl_own_image(p, stored));
    return pl_has(state, "$branch", 2) ? pl_open_term(p->run.scan, pl_part(p, state, 1)) : state;
}
/* What the REST of a clause does for each further answer of CALL, and what waits for its
 * variables. */
static Atom *delivery(Pl *p, const PlRest *rest, Atom *call) {
    Atom *parts[] = {rest->output, call, rest->goal, NULL};
    Atom *state = pl_term_of(p, "$delivery", parts, 3);
    if ((parts[3] = pl_waits_of_branch(p, state)))
        state = pl_term_of(p, "$delivery", parts, 4);
    return branch_apart(p, rest, pl_replace_parts(p, rest, state), parts[3]);
}
static void subscribe_tail(Pl *p, Table *e, Watch *source, Table *child, Atom *state) {
    Arena *pool = &e->storage->arena;
    Atom *saved = atom_deep_copy(pool, pl_ordered_image(p, state));
    if (!saved)
        pl_exhausted();
    Transfer *t = pl_raw(pool, sizeof(*t));
    *t = (Transfer){.next = e->transfers, .pair = saved, .source = source,
                    .child = child ? (CallReads *)child->reads : NULL,
                    .since = source ? source->revision : child ? child->answers.count : 0,
                    .series = child ? child->series : 0};
    e->transfers = t;
}

static bool forwarding(const Transfer *t) {
    return t && !t->source && !t->child;
}

void pl_table_reads(Pl *p, Pred *pred, Atom *goal, Goal *after) {
    Table *e = p->run.producer->current;
    if (!is_current(e))
        return;
    Atom *image = pl_ordered_image(p, goal);
    Watch *watch = subscribe(p, p->tables, pred, image, pred->revision, p->owned.scope, e->shared);
    record_read(p->tables, e, watch, (CettaProducerObservation){
        .revision = &watch->revision, .observed = watch->revision});
    if (!(e->predicate->kept & PL_MONOTONIC) || e->restart_body)
        return;
    PlRest rest;
    Atom *state = NULL;
    if ((pred->source_modes & PL_MONOTONIC) && !pred->rules && !pred->wrapping &&
        !(pred->marks & PL_DET) && !e->inputs && !e->fold &&
        p->run.conditioned == p->run.producer->condition_base &&
        !forwarding(e->transfers) && pl_table_continuation(p, goal, after, &rest))
        state = delivery(p, &rest, goal);
    if (!state) {
        e->restart_body = true;
        return;
    }
    subscribe_tail(p, e, watch, NULL, state);
}
static void reads_table(Pl *p, Table *e) {
    Producer *reader = p->run.producer;
    if (!reader || !is_current(reader->current))
        return;
    Table *target = reader->current;
    if (is_current(e))
        record_read(p->tables, target, e, (CettaProducerObservation){
            .producer = footprint(p->tables, e)});
}

/* The dependency is registered on entry. Only on return do we know
 * the length of the completed prefix, including the empty one. */
static void subscribe_result(Pl *p, Producer *reader, Table *e, Goal *g) {
    Table *target = reader->current;
    if (!(target->predicate->kept & PL_MONOTONIC) || target->restart_body)
        return;
    PlRest rest;
    if (!(e->predicate->kept & PL_MONOTONIC) || e->rank != UINT32_MAX || g->negative ||
        target->inputs || e->inputs || !e->reads ||
        p->run.conditioned != reader->condition_base ||
        !pl_table_continuation(p, g->table.call, g->next, &rest)) {
        target->restart_body = true;
        return;
    }
    /* A selected answer can be replaced in place. Only pure forwarding
     * can re-read the whole selection without replaying a consumer. It
     * rebuilds the result from all of its stored calls, with no old seed. */
    if (e->join) {
        if (g->next->op != TABLE_SAVE || target->separate_answer ||
            waits_within(p, pl_term(p, "-", rest.output, g->table.call)) ||
            (target->transfers && !forwarding(target->transfers))) {
            target->restart_body = true;
            return;
        }
        Atom *input = pl_term(p, ":", pl_module_atom(p, e->predicate->module), g->table.call);
        subscribe_tail(p, target, NULL, NULL, pl_term(p, "-", rest.output, input));
        return;
    }
    if (forwarding(target->transfers)) {
        target->restart_body = true;
        return;
    }
    subscribe_tail(p, target, NULL, e, delivery(p, &rest, g->table.call));
}

void pl_table_forget(Pl *p, Pred *pred) {
    p->table_declarations_changed |= pred->tabled;
    pred->tabled = false;
    pl_enclose(pred);
    pred->join = NULL;
    Tables *s = p->tables;
    if (s)
        for (uint32_t i = 0; i < s->calls.count; ++i) {
            Table *e = s->calls.items[i].table;
            if (e->predicate == pred) {
                if (e->writer)
                    e->retire = true;
                else
                    abandon(s, e);
            }
        }
}

typedef struct PlTableJoin {
    unsigned column; /* one-based tuple coordinate */
    enum { MINIMUM, MAXIMUM, FIRST_VALUE, USER_JOIN } kind;
    Name module, predicate;
    /* Several outputs, or one whose mode is none of the above, count as one value, which
     * is s(Output...). '$join_outputs'/4 joins two of them by the list of their MODES. */
    Atom *modes;
    unsigned count, *columns;
} Join;

/* A reported wrapper can outlive the clause that was current when
 * inspected. Its name is owned by the handle, and an invocation checks
 * that the same predicate still owns it in the current database. */
typedef struct {
    PlOpaque is;
    size_t size;
    char name[];
} TableClosure;

static size_t closure_display(const void *x, char *out, size_t cap) {
    return (size_t)snprintf(out, cap, "<closure>(%s)", ((const TableClosure *)x)->name);
}
static Atom *closure_inspect(const void *x, Arena *arena) {
    (void)x;
    return atom_symbol(arena, "PrologTableClosure");
}
static size_t closure_bytes(const void *x) {
    return ((const TableClosure *)x)->size;
}
static const CettaStructuralClass closure_type = {
    "PrologTableClosure", pl_opaque_retain, pl_opaque_release, pl_opaque_equal,
    pl_opaque_order, pl_opaque_hash, closure_display, closure_inspect, closure_bytes};

bool pl_is_table_handle(const Atom *a) {
    return atom_is_structural(a) && cetta_structural_class(a->ground.ptr) == &closure_type;
}
bool pl_table_handle(Pl *p, const PlCall *call) {
    return pl_is_table_handle(pl_value(p, call->args[0]));
}
static Pred *table_owner(Pl *p, Atom *qualified, Atom **head) {
    Name module = NULL;
    *head = pl_unqualified(p, qualified, "module", &module);
    unsigned arity = 0;
    Name name = *head ? pl_called(p, *head, &arity) : NULL;
    if (!name)
        return NULL;
    Pred *pred = pl_lookup_procedure(p, module, name, arity);
    return pred && pred->tabled ? pred : NULL;
}
/* The number of the output, or the list of their numbers if there are several. */
static Atom *output_columns(Pl *p, const Join *join) {
    if (!join || join->count < 2)
        return pl_integer_atom(p, join ? join->column : 0);
    Atom **columns = pl_raw(p->heap, join->count * sizeof(*columns));
    for (unsigned i = 0; i < join->count; ++i)
        columns[i] = pl_integer_atom(p, join->columns[i]);
    return pl_atom_list(p, columns, join->count, NULL);
}
bool pl_table_descriptor(Pl *p, const PlCall *call) {
    Atom *head;
    Pred *pred = table_owner(p, call->args[0], &head);
    if (!pred)
        return false;
    if (!pred->table_closure) {
        size_t length = strlen(pred->name) + 16;
        size_t bytes = sizeof(TableClosure) + length;
        Atom *token = pl_opaque_atom(p, &p->db, &closure_type, bytes, ++p->serial);
        TableClosure *closure = token->ground.ptr;
        closure->size = bytes;
        snprintf(closure->name, length, "%s/%u", pred->name, pred->arity);
        pred->table_closure = token;
    }
    Atom *kind = pred->join ? pl_term(p, "mode", output_columns(p, pred->join))
                 : pl_symbol_atom(p, (pred->kept & PL_SUBSUMPTIVE) ? "subsumptive"
                                    : pred->limits && pred->limits->subgoal ? "abstract" : "variant");
    return meet(p, call->args[1], pred->table_closure) && meet(p, call->args[2], kind);
}

/* '$table_calls'(+Head, -Goals): what the tables of a predicate call by themselves. */
bool pl_table_calls(Pl *p, const PlCall *call) {
    Atom *head;
    const Pred *pred = table_owner(p, call->args[0], &head);
    if (p->error)
        return false;
    const Join *join = pred ? pred->join : NULL;
    Atom **goals = pl_raw(p->heap, ((join ? join->count : 0) + 1) * sizeof(*goals));
    size_t n = 0;
    for (unsigned i = 0; join && join->kind == USER_JOIN && i < join->count; ++i) {
        Atom *x[3], *mode = join->modes ? pl_part(p, join->modes, i) : NULL;
        Name module = join->module, name = join->predicate;
        bool order = mode && pl_has(mode, "po", 1);
        if (mode && !order && !pl_has(mode, "lattice", 1))
            continue;
        for (unsigned k = 0; k < 3; ++k)
            x[k] = pl_new_variable(p, &p->run.scan->terms, &(PlMade){0});
        if (mode) {
            Atom *called = pl_part(p, mode, 0);
            module = atom_name_cstr(pl_part(p, called, 0));
            name = atom_name_cstr(pl_part(p, called, 1));
        }
        Atom *goal = order ? pl_term(p, name, x[0], x[1]) : pl_term(p, name, x[0], x[1], x[2]);
        goals[n++] = pl_term(p, ":", mode ? pl_symbol_atom(p, module) : pl_module_atom(p, module), goal);
    }
    return meet(p, call->args[1], pl_atom_list(p, goals, n, NULL));
}

bool pl_table_entry(Pl *p, const PlCall *call) {
    Atom *token = pl_value(p, call->args[0]), *head;
    if (!pl_is_table_handle(token))
        return pl_atom_type(p, "closure", token);
    Pred *pred = table_owner(p, call->args[1], &head);
    if (!pred || !pred->table_closure || !pl_identical(p, token, pred->table_closure))
        return !p->error && pl_atom_existence(p, "closure", token);
    const Goal *g = call->goal;
    if (call->signature->arity == 2) {
        p->run.asked = pl_invoke_clauses(p, pred, head, g->next);
        return p->run.asked != NULL;
    }
    Goal *read = pl_goal(p, TABLE_ENTER, g->next, g->handler, g->cut);
    read->table.predicate = pred;
    read->table.call = head;
    read->table.worker = call->args[2];
    read->table.refresh = read->table.checked_below = false;
    p->run.asked = read;
    return true;
}

/* The predicate of ARITY arguments that a mode names, as M:Name. */
static Atom *mode_predicate(Pl *p, Atom *mode, Name module, unsigned arity) {
    Atom *fn = pl_unqualified(p, pl_part(p, mode, 0), "atom", &module);
    if (!fn)
        return NULL;
    unsigned given = arity;
    Name name = NULL;
    if (pl_has(fn, "/", 2)) {
        Atom *n = pl_part(p, fn, 1);
        given = pl_is_int64(n) && n->ground.ival >= 0 && n->ground.ival <= PL_MAX_ARITY
                    ? (unsigned)n->ground.ival : 0;
        fn = pl_part(p, fn, 0);
        name = pl_called(p, fn, &(unsigned){0});
    } else if ((arity == 3 || fn->kind == ATOM_SYMBOL) && fn->kind != ATOM_VAR &&
               (name = pl_called(p, fn, &given)) && !given)
        given = arity;
    if (fn->kind == ATOM_VAR)
        return pl_instantiation(p) ? fn : NULL;
    if (!name)
        return pl_atom_type(p, "atom", fn) ? fn : NULL;
    if (given != arity)
        return pl_atom_domain(p, arity == 3 ? "lattice_arity" : "po_arity", pl_integer_atom(p, given)) ? fn : NULL;
    return pl_term(p, ":", pl_module_atom(p, module), pl_symbol_atom(p, name));
}
/* Index positions form the answer key. The other ones are outputs. One of them can carry any
 * product lattice by supplying an ordinary ternary join predicate. */
static bool output_modes(Pl *p, Atom *spec, Name module, Join *join) {
    unsigned room = spec->expr.len;
    Atom **modes = pl_raw(p->heap, room * sizeof(*modes));
    unsigned *columns = pl_raw(p->heap, room * sizeof(*columns));
    for (unsigned i = 0; i + 1 < spec->expr.len; ++i) {
        Atom *t = pl_part(p, spec, i);
        if (t->kind == ATOM_VAR || pl_has(t, "index", 0) || pl_has(t, "+", 0))
            continue;
        bool order = pl_has(t, "po", 1);
        if (order || pl_has(t, "lattice", 1)) {
            Atom *called = mode_predicate(p, t, module, order ? 2 : 3);
            if (!called)
                return false;
            t = pl_term(p, order ? "po" : "lattice", called);
        } else if (pl_has(t, "-", 0))
            t = pl_symbol_atom(p, "first");
        else if (!pl_has(t, "first", 0) && !pl_has(t, "last", 0) && !pl_has(t, "min", 0) &&
                 !pl_has(t, "max", 0) && !pl_has(t, "sum", 0))
            return pl_atom_domain(p, "tabled_mode", t);
        columns[join->count] = i + 1;
        modes[join->count++] = t;
    }
    if (!join->count)
        return true;
    Atom *only = join->count == 1 ? modes[0] : NULL;
    join->column = columns[0];
    if (only && pl_has(only, "min", 0))
        join->kind = MINIMUM;
    else if (only && pl_has(only, "max", 0))
        join->kind = MAXIMUM;
    else if (only && pl_has(only, "first", 0))
        join->kind = FIRST_VALUE;
    else {
        join->kind = USER_JOIN;
        if (only && pl_has(only, "lattice", 1)) {
            Atom *called = pl_part(p, only, 0), *home = pl_part(p, called, 0);
            join->module = atom_is_symbol(home, "user") ? NULL : atom_name_cstr(home);
            join->predicate = atom_name_cstr(pl_part(p, called, 1));
        } else {
            join->columns = pl_raw(&p->db, join->count * sizeof(*columns));
            memcpy(join->columns, columns, join->count * sizeof(*columns));
            if (!(join->modes = atom_deep_copy(&p->db, pl_atom_list(p, modes, join->count, NULL))))
                pl_exhausted();
        }
    }
    return true;
}

static bool declare(Pl *p, const PlDeclared *open, bool enabled) {
    Join join = {0};
    unsigned arity = 0;
    Atom *spec = open->part;
    Name module = open->module;
    Name name = pl_called(p, spec, &arity);
    if (name && arity && !pl_has(spec, "/", 2) && !pl_has(spec, "//", 2)) {
        if (enabled && !output_modes(p, spec, module, &join))
            return false;
        spec = pl_indicator_atom(p, name, arity);
    } else if (spec->kind == ATOM_SYMBOL)
        spec = pl_indicator_atom(p, name, 0);
    else if (spec->kind != ATOM_VAR && !name)
        return pl_atom_type(p, "table_declaration", spec);
    Pred *pred = pl_effective_pred(pl_indicated(p, module, spec, enabled));
    if (!pred)
        return !p->error && !enabled;
    /* A declaration can be loaded on another producer's behalf.
     * Only the predicate undergoing a change must be quiescent.
     * This includes a suspended producer on a different worker. */
    if (pred->tabled && p->tables && p->tables->building)
        for (uint32_t i = 0; i < p->tables->calls.count; ++i) {
            const Table *e = p->tables->calls.items[i].table;
            if (e->predicate == pred && e->writer)
                return pl_atom_permission(p, "modify", "active_table", pl_owner_atom(p, pred));
        }
    Join *selected = join.column ? pl_raw(&p->db, sizeof(*selected)) : NULL;
    if (selected) *selected = join;
    PlTableLimits limits = open->limits;
    bool bounded = enabled && (limits.subgoal || limits.answer || limits.count);
    PlTableLimits *bounds = bounded ? pred->limits : NULL;
    if (bounded && !bounds)
        bounds = pl_raw(&p->db, sizeof(*bounds));
    if (pred->tabled)
        pl_table_forget(p, pred);
    if (open->also) {
        pl_define(p, pred);
        pl_dynamic(p, pred);
    }
    p->table_declarations_changed |= enabled;
    pred->tabled = enabled;
    if (bounds)
        *bounds = limits;
    pred->limits = bounds;
    if (!enabled)
        pred->table_closure = NULL;
    pred->kept = open->kept;
    if (!(pred->kept & PL_UNFOLLOWED))
        pred->kept |= pred->source_modes;
    pl_enclose(pred);
    pred->join = selected;
    return true;
}
bool pl_table_declare(Pl *p, Atom *spec, Name module, bool enabled) {
    PlDeclared *open = pl_declared(p, spec, module);
    if (open && enabled)
        open->kept = p->table_defaults & ~PL_LAZY;
    while (pl_next_declared(p, &open)) {
        if (pl_has(open->part, "as", 2)) {
            if (!pl_declared_options(p, open, true))
                return false;
            continue;
        }
        if (open->kept & PL_CURRENT)
            open->kept |= p->table_defaults & PL_LAZY;
        if (!declare(p, open, enabled))
            return false;
        open = open->next;
    }
    return !p->error;
}

/* table/1, untable/1 and abolish_all_tables/0 */
bool pl_table(Pl *p, const PlCall *call) {
    return call->signature->arity ? pl_table_declare(p, call->args[0], NULL, call->signature->variant)
                                  : pl_tables_clear(p);
}

static bool selected_predicate(Pl *p, const Pred *pred, const Atom *name, const Atom *arity) {
    return (name->kind != ATOM_SYMBOL || pl_symbol_spelling(p, atom_symbol_register_id(name)) == pred->name) &&
           (!pl_is_int64(arity) || arity->ground.ival == pred->arity);
}
/* '$tables'(?Name, ?Arity, -Tables) has Place-(Module:Goal) for each complete table of such a
 * predicate, '$growing_tables'/3 those that this thread is computing. '$abolish_table'(+Place)
 * takes one away; who reads its answers goes on. */
bool pl_table_list(Pl *p, const PlCall *call) {
    const Tables *s = p->tables;
    const Atom *name = pl_value(p, call->args[0]), *arity = pl_value(p, call->args[1]);
    uint32_t end = s ? s->calls.count : 0;
    Atom **items = NULL;
    size_t n = 0, room = 0;
    unsigned kind = call->signature->variant;
    for (uint32_t i = 0; kind != 3 && i < end; ++i) {
        Table *e = s->calls.items[i].table;
        const Pred *pred = e->predicate;
        bool growing = e->writer && e->scope == p->owned.scope;
        if (e->abandoned || (kind == 4 ? !growing : e->writer != NULL) || !accessible(p, e) ||
            !selected_predicate(p, pred, name, arity) || (kind && kind != 4 && !is_current(e)))
            continue;
        if (kind == 1 && validated(p, e))
            continue;
        Name home = pl_is_system(p, pred->module) ? p->system : pred->module;
        Atom *goal = pl_term(p, ":", pl_module_atom(p, home),
                             recalled(p, &s->calls.items[i]));
        PUSH_TEMP(items, n, room, kind == 2 ? goal : pl_term(p, "-", pl_integer_atom(p, e->id), goal));
    }
    if (s && (kind == 2 || kind == 3))
        for (const ReadFamily *r = s->sources; r; r = r->next) {
            const Pred *pred = r->predicate;
            if ((!r->shared && r->scope != p->owned.scope) ||
                pred->tabled || !selected_predicate(p, pred, name, arity))
                continue;
            for (uint32_t i = 0; i < r->calls.count; ++i) {
                Atom *goal = pl_term(p, ":", pl_module_atom(p, pred->module),
                                     pl_own_image(p, r->calls.items[i].tuple));
                if (kind == 3)
                    goal = pl_term(p, "-", goal, pl_integer_atom(p, r->calls.items[i].watch->bytes));
                PUSH_TEMP(items, n, room, goal);
            }
        }
    Atom *list = pl_atom_list(p, items, n, NULL);
    pl_drop(items);
    return meet(p, call->args[2], list);
}
static Table *complete_table(Pl *p, Atom *arg) {
    Atom *place = pl_value(p, arg);
    if (!pl_is_int64(place) || place->ground.ival < 0)
        return NULL;
    Table *e = by_id(p->tables, place->ground.ival);
    return e && !e->writer && accessible(p, e) ? e : NULL;
}
/* The public handle names a table across collections, independently of
 * its current storage slot. Inspecting an invalid table does not run it. */
bool pl_table_details(Pl *p, const PlCall *call) {
    Table *e = complete_table(p, call->args[0]);
    if (!e)
        return false;
    const Pred *pred = e->predicate;
    Name home = pl_is_system(p, pred->module) ? p->system : pred->module;
    bool stale = is_current(e) && !validated(p, e);
    if (call->signature->variant) {
        Atom *updates = is_current(e)
            ? pl_term(p, "updates", pl_integer_atom(p, e->counts.invalidated),
                      pl_integer_atom(p, e->counts.reevaluated))
            : pl_symbol_atom(p, "plain");
        Atom *reads = pl_term(p, "reads", pl_integer_atom(p, e->counts.calls),
                              pl_integer_atom(p, e->counts.waits),
                              pl_integer_atom(p, e->counts.deadlocks));
        Atom *metrics = pl_term(p, "counts", pl_integer_atom(p, e->answers.count),
            pl_integer_atom(p, e->answers.capacity), pl_integer_atom(p, e->bytes),
            pl_integer_atom(p, e->counts.duplicates), reads, updates);
        return meet(p, call->args[1], metrics);
    }
    Atom *goal = recalled(p, &p->tables->calls.items[e->slot]);
    return meet(p, call->args[1], pl_module_atom(p, home)) &&
           meet(p, call->args[2], goal) &&
           meet(p, call->args[3], pl_symbol_atom(p, stale ? "invalid" : "complete")) &&
           meet(p, call->args[4], pl_integer_atom(p, e->answers.count)) &&
           meet(p, call->args[5], output_columns(p, e->join));
}

/* A repeated explicit invalidation cannot change an already stale
 * result. Otherwise record the end of its generation. All dependent
 * results see it through the ordinary validation walk. */
bool pl_table_invalidate(Pl *p, const PlCall *call) {
    Table *e = complete_table(p, call->args[0]);
    if (!e || !is_current(e) || !validated(p, e))
        return true;
    CettaProducerFootprint *f = footprint(p->tables, e);
    CettaProducerObservation *expiry = pl_raw(&p->tables->storage->arena, sizeof(*expiry));
    *expiry = (CettaProducerObservation){
        .next = f->first, .revision = &p->generation, .observed = p->generation};
    f->first = expiry;
    ++p->generation;
    return true;
}

/* Materialize an observation only when asked. Follow each reached
 * result once. A cycle can reach the source itself, but an empty path
 * contributes no edge. Each exposed goal gets fresh variables. */
static Atom *table_inputs(Pl *p, Table *e, Atom *mode, bool *restart) {
    bool queued = mode && atom_is_symbol(mode, "queued");
    bool forced = !mode || atom_is_symbol(mode, "forced");
    bool transitive = forced || atom_is_symbol(mode, "transitive");
    bool must_restart = false;
    const CettaProducerFootprint *node = e->reads, **todo = NULL;
    Atom **items = NULL;
    size_t n = 0, room = 0, pending = 0, space = 0;
    PlMap visited = {0};
    while (node) {
        for (const CettaProducerObservation *r = node->first; r; r = r->next) {
            if (r->revision == &p->generation) {
                must_restart |= r->observed != p->generation;
                continue;
            }
            const Pred *pred;
            Atom *goal;
            if (r->revision) {
                const Watch *w = (const Watch *)r->revision;
                bool lost = r->observed < w->forced || r->observed > w->revision;
                must_restart |= lost;
                if (forced || (queued && (lost || r->observed == w->revision)))
                    continue;
                if (!pl_first_visit(p, &visited, w, NULL))
                    continue;
                pred = w->predicate;
                goal = w->goal;
            } else {
                const CallReads *child = (const CallReads *)r->producer;
                if (!pl_first_visit(p, &visited, child, NULL))
                    continue;
                pred = child->predicate;
                goal = child->goal;
                if (transitive && r->producer != e->reads)
                    PUSH_TEMP(todo, pending, space, r->producer);
                if (forced || queued)
                    continue;
            }
            Atom *input = pl_term(p, ":", pl_module_atom(p, pred->module), pl_own_image(p, goal));
            if (queued) {
                const Watch *w = (const Watch *)r->revision;
                Atom *refs = pl_atom_list(p, NULL, 0, NULL);
                for (const Addition *d = w->added; d && d->after > r->observed; d = d->earlier) {
                    Clause *source = pl_live(p, d->birth);
                    if (!source || !pl_accessible(source, p->owned.scope))
                        continue;
                    Atom *ref = pl_reference_atom(p, &p->run.scan->terms, source);
                    refs = pl_atom_list(p, &ref, 1, refs);
                }
                if (cetta_term_is_nil(refs, p->lists))
                    continue;
                input = pl_term(p, "-", input, refs);
            }
            PUSH_TEMP(items, n, room, input);
        }
        node = pending ? todo[--pending] : NULL;
    }
    pl_drop(todo);
    if (restart)
        *restart = must_restart;
    if (forced)
        return mode ? pl_symbol_atom(p, must_restart ? "true" : "false") : NULL;
    Atom *list = pl_atom_list(p, items, n, NULL);
    pl_drop(items);
    return list;
}
bool pl_table_inputs(Pl *p, const PlCall *call) {
    Table *e = complete_table(p, call->args[0]);
    if (!e || !is_current(e))
        return false;
    return meet(p, call->args[2], table_inputs(p, e, pl_value(p, call->args[1]), NULL));
}

/* What a call has from all that it reads, directly or not. */
enum { OUT_OF_DATE = 1, READS_SOURCE = 2, LOST_INPUT = 4, ON_DEMAND = 8 };
#define NO_CALL UINT32_MAX
typedef struct {
    CettaProducerFootprint *reads;
    const CettaProducerObservation *rest; /* the reads that the walk has yet to follow */
    uint32_t above, low, part;            /* who led here, and the component when it is known */
    uint32_t reader;                      /* one plus its number, if this call is told */
    unsigned found;
} ReadCall;
typedef struct {
    ReadCall *items;
    uint32_t *open;
    size_t count, room, depth, height;
    uint32_t parts;
    PlMap places;
} ReadWalk;
/* Every call and every read is met once, also over a cycle. A component is complete after all
 * that it reads, so that the numbers of the components go from the sources to the readers. */
static uint32_t walk_reads(Pl *p, ReadWalk *w, CettaProducerFootprint *root, const Pred *source) {
    CettaProducerFootprint *next = root;
    uint32_t above = NO_CALL, at = 0;
    for (;;) {
        if (next) {
            void **place = pl_entry(p, &w->places, next, NULL);
            uint32_t known = (uint32_t)(uintptr_t)*place;
            if (known && above == NO_CALL)
                return known - 1;
            if (!known) {
                if (w->count == NO_CALL - 1)
                    pl_exhausted();
                at = (uint32_t)w->count;
                *place = (void *)(uintptr_t)(at + 1);
                PUSH_TEMP(w->items, w->count, w->room, ((ReadCall){
                    .reads = next, .rest = next->first, .above = above, .low = at, .part = NO_CALL,
                    .found = ((const CallReads *)next)->predicate->kept & PL_LAZY ? ON_DEMAND : 0}));
                PUSH_TEMP(w->open, w->depth, w->height, at);
            } else if (w->items[known - 1].part != NO_CALL)
                w->items[at].found |= w->items[known - 1].found;
            else if (known - 1 < w->items[at].low)
                w->items[at].low = known - 1;
            next = NULL;
        }
        ReadCall *c = &w->items[at];
        const CettaProducerObservation *r = c->rest;
        if (r) {
            c->rest = r->next;
            if (!r->revision) {
                next = r->producer;
                above = at;
                continue;
            }
            if (r->observed != *r->revision)
                c->found |= OUT_OF_DATE;
            if (r->revision == &p->generation) {
                if (r->observed != p->generation)
                    c->found |= LOST_INPUT;
                continue;
            }
            const Watch *input = (const Watch *)r->revision;
            if (r->observed < input->forced || r->observed > input->revision)
                c->found |= LOST_INPUT;
            if (input->predicate == source)
                c->found |= READS_SOURCE;
            if (input->predicate->kept & PL_LAZY)
                c->found |= ON_DEMAND;
            continue;
        }
        if (c->low == at) {
            size_t first = w->depth;
            unsigned found = 0;
            do
                found |= w->items[w->open[--first]].found;
            while (w->open[first] != at);
            while (w->depth > first) {
                ReadCall *member = &w->items[w->open[--w->depth]];
                member->found = found;
                member->part = w->parts;
            }
            ++w->parts;
        }
        if (c->above == NO_CALL)
            return at;
        ReadCall *up = &w->items[c->above];
        if (c->part != NO_CALL)
            up->found |= c->found;
        else if (c->low < up->low)
            up->low = c->low;
        at = c->above;
    }
}
typedef struct {
    Table *table;
    uint32_t call, later; /* the first of those that read it and are told after it */
    bool follows, told;
} TableReader;
typedef struct {
    uint32_t reader, next;
} LaterReader;
typedef struct {
    uint64_t id;
    uint32_t reader;
} ReaderOrder;
static int newest_first(const void *x, const void *y) {
    const ReaderOrder *a = x, *b = y;
    return a->id < b->id ? 1 : a->id > b->id ? -1 : 0;
}
/* '$table_readers'(+Clause, -Readers): the tables that follow a relation by its additions and
 * miss Clause now, as reader(Place, Goal, Mode) in the order in which they are told. A chain is
 * told from its source to its end, and a fork one arm after the other, the older first. A table
 * that lost an input is built again when somebody asks, and so is a lazy one. */
bool pl_table_readers(Pl *p, const PlCall *call) {
    const Tables *s = p->tables;
    const Clause *added = pl_referenced(p, pl_value(p, call->args[0]));
    const Pred *source = added ? added->owner : NULL;
    ReadWalk w = {0};
    TableReader *readers = NULL;
    size_t count = 0, room = 0;
    for (uint32_t i = 0; source && s && i < s->calls.count; ++i) {
        Table *e = s->calls.items[i].table;
        if (e->abandoned || e->writer || !e->reads || !accessible(p, e) || !is_current(e) ||
            !e->predicate->tabled || !(e->predicate->kept & PL_MONOTONIC))
            continue;
        uint32_t at = walk_reads(p, &w, e->reads, source);
        unsigned found = w.items[at].found;
        if (!(found & OUT_OF_DATE)) {
            e->stale = false;
            continue;
        }
        if (!e->stale)
            ++e->counts.invalidated;
        e->stale = true;
        bool watched = !e->join && e->predicate->watched;
        if (!(found & READS_SOURCE) || found & LOST_INPUT || (found & ON_DEMAND && !watched))
            continue;
        w.items[at].reader = (uint32_t)count + 1;
        PUSH_TEMP(readers, count, room, ((TableReader){.table = e, .call = at, .later = NO_CALL}));
    }
    ReaderOrder *order = pl_raw(&p->scratch, (count + 1) * sizeof(*order));
    for (size_t i = 0; i < count; ++i)
        order[i] = (ReaderOrder){readers[i].table->id, (uint32_t)i};
    qsort(order, count, sizeof(*order), newest_first);
    LaterReader *later = NULL;
    size_t links = 0, link_room = 0;
    for (size_t k = 0; k < count; ++k) {
        uint32_t i = order[k].reader;
        TableReader *e = &readers[i];
        for (const CettaProducerObservation *r = e->table->reads->first; r; r = r->next) {
            const ReadCall *read = r->revision ? NULL
                : &w.items[(uint32_t)(uintptr_t)pl_lookup(&w.places, r->producer) - 1];
            if (!read || !read->reader)
                continue;
            uint32_t j = read->reader - 1, part = w.items[e->call].part;
            if (read->part > part || (read->part == part && j >= i))
                continue;
            PUSH_TEMP(later, links, link_room, ((LaterReader){i, readers[j].later}));
            readers[j].later = (uint32_t)links - 1;
            e->follows = true;
        }
    }
    Atom **items = pl_raw(&p->scratch, (count + 1) * sizeof(*items));
    uint32_t *stack = NULL;
    size_t n = 0, depth = 0, height = 0;
    for (size_t k = count; k-- > 0;) {
        uint32_t i = order[k].reader;
        if (readers[i].follows)
            continue;
        for (;;) {
            TableReader *e = &readers[i];
            if (!e->told) {
                e->told = true;
                Table *table = e->table;
                Name home = pl_is_system(p, table->predicate->module) ? p->system : table->predicate->module;
                items[n++] = pl_term(p, "reader", pl_integer_atom(p, table->id),
                    pl_term(p, ":", pl_module_atom(p, home), recalled(p, &s->calls.items[table->slot])),
                    pl_symbol_atom(p, !table->join && table->predicate->watched ? "watched" : "ordinary"));
                PUSH_TEMP(stack, depth, height, e->later);
            }
            while (depth && stack[depth - 1] == NO_CALL)
                --depth;
            if (!depth)
                break;
            const LaterReader *link = &later[stack[depth - 1]];
            stack[depth - 1] = link->next;
            i = link->reader;
        }
    }
    Atom *list = pl_atom_list(p, items, n, NULL);
    pl_drop(stack);
    pl_drop(later);
    pl_drop(readers);
    pl_drop(w.open);
    pl_drop(w.items);
    return meet(p, call->args[1], list);
}
bool pl_table_abolish(Pl *p, const PlCall *call) {
    Table *e = complete_table(p, call->args[0]);
    if (e)
        abandon(p->tables, e);
    return true;
}

static Tuple *append(Arena *a, Relation *set, Atom *image, Pred *pred) {
    if (set->count == set->capacity) {
        size_t cap = set->capacity ? 2 * (size_t)set->capacity : 1;
        if (cap > UINT32_MAX || cap > SIZE_MAX / sizeof(Tuple))
            pl_exhausted();
        Tuple *items = pl_raw(a, cap * sizeof(*items));
        if (set->count)
            memcpy(items, set->items, set->count * sizeof(*items));
        set->items = items;
        set->capacity = cap;
    }
    uint32_t n = set->count;
    Table *e = NULL;
    if (pred) {
        e = pl_alloc(a, sizeof(*e));
        e->slot = n;
        e->rank = UINT32_MAX;
        e->predicate = pred;
        e->join = pred->join;
    }
    Tuple *item = &set->items[n];
    *item = (Tuple){.tuple = image, .table = e, .next = UINT32_MAX};
    set->count++;
    return item;
}

static Tuple *publish(Arena *a, Relation *set, Atom *image, Pred *pred,
                      uint32_t hash, uint32_t first) {
    uint32_t n = set->count;
    Tuple *item = append(a, set, image, pred);
    if (first != UINT32_MAX) {
        item->next = set->items[first].next;
        set->items[first].next = n;
    } else if (cetta_gslt_u32_index_insert_unique_v1(&set->index, hash, n) !=
               CETTA_GSLT_U32_INDEX_INSERTED_V1) {
        --set->count;
        pl_exhausted();
    }
    return item;
}

static Tuple *find_variant(Pl *, Relation *, Pred *, Atom *, bool, uint32_t, uint32_t *);

static Watch *subscribe(Pl *p, Tables *s, Pred *pred, Atom *image, uint64_t revision,
                        uint64_t scope, bool shared) {
    Arena *pool = &s->storage->arena;
    ReadFamily *r = pred->readers;
    if (shared && !(pred->marks & PL_THREAD_LOCAL))
        scope = 0;
    while (r && (r->owner != s || r->scope != scope || r->shared != shared))
        r = r->sibling;
    if (!r) {
        r = pl_alloc(pool, sizeof(*r));
        r->owner = s;
        r->scope = scope;
        r->shared = shared;
        r->pinned = !shared && p->journal.depth != 0;
        r->predicate = pred;
        r->sibling = pred->readers;
        r->next = s->sources;
        pred->readers = s->sources = r;
    }
    uint32_t hash = term_graph_variant_hash(image, p->lists, atom_hash), first;
    Tuple *known = find_variant(p, &r->calls, NULL, image, false, hash, &first);
    if (known)
        return known->watch;
    size_t before = pool->live_bytes;
    Atom *saved = atom_deep_copy(pool, image);
    if (!saved)
        pl_exhausted();
    Watch *watch = pl_alloc(pool, sizeof(*watch));
    watch->bytes = pool->live_bytes - before + sizeof(Tuple);
    watch->revision = watch->issued = revision;
    watch->predicate = pred;
    watch->scope = scope;
    watch->shared = shared;
    watch->goal = saved;
    uint32_t at = r->calls.count;
    publish(pool, &r->calls, saved, NULL, hash, first)->watch = watch;
    /* All earlier variants were unkeyed if the first usable column is
     * only discovered now. They already belong to the wildcard posting. */
    if (!r->linear) {
        if (!r->column)
            for (unsigned i = 1; i <= pred->arity; ++i)
                if (pl_read_key(p, saved, i)) {
                    r->column = i;
                    break;
                }
        uint32_t key = pl_read_key(p, saved, r->column), entry;
        if (cetta_gslt_u32_index_find_v1(&r->postings, key, &entry)) {
            Watch *head = r->calls.items[entry].watch;
            watch->next = head->next;
            head->next = watch;
        } else if (cetta_gslt_u32_index_insert_unique_v1(&r->postings, key, at) !=
                   CETTA_GSLT_U32_INDEX_INSERTED_V1) {
            /* The index is dispensable. Keep every observed variant. */
            cetta_gslt_u32_index_free_v1(&r->postings);
            r->linear = true;
        }
    }
    return watch;
}

static void revise_read(Pl *p, Tables *owner, Watch *w, const Clause *c, PlEditScope scope,
                        bool reserve) {
    if (c && !(w->predicate->kept & PL_ABSTRACT) && pl_disjoint_head(p, w->goal, c))
        return;
    if (reserve) {
        if (!w->reserved)
            w->reserved = pl_raw(&owner->storage->arena, sizeof(*w->reserved));
        return;
    }
    if (scope == PL_UNDO_ADDITION && w->added && w->added->birth == c->born &&
        w->added->after == w->revision) {
        w->revision = w->added->before;
        w->added = w->added->earlier;
        return;
    }
    uint64_t old = w->revision;
    w->revision = ++w->issued;
    if (c && (w->predicate->source_modes & PL_MONOTONIC) && c->died == UINT64_MAX &&
        scope != PL_PRIVATE_RETRACT && scope != PL_UNDO_RETRACTION && scope != PL_UNDO_ADDITION) {
        /* Local publication already reserved its cell. A remote edit
         * discovered while leaving a pinned view cannot fail the unwind. */
        Arena *pool = &owner->storage->arena;
        Addition *delta = w->reserved;
        w->reserved = NULL;
        if (!delta && arena_try_reserve(pool, sizeof(*delta)))
            delta = arena_alloc(pool, sizeof(*delta));
        if (delta) {
            *delta = (Addition){w->added, old, w->revision, c->born};
            w->added = delta;
            return;
        }
    }
    w->added = NULL;
    w->forced = w->revision;
}

/* Preserve only the suffix that a surviving observer may still need.
 * Several observers can share a watch at different revisions. */
static void copy_additions(Arena *pool, Watch *to, const Watch *from, uint64_t since) {
    to->issued = from->issued;
    to->forced = from->forced;
    Addition **slot = &to->added;
    for (const Addition *d = from->added; d && d->after > since; d = d->earlier) {
        if (!*slot) {
            *slot = pl_raw(pool, sizeof(**slot));
            **slot = *d;
            (*slot)->earlier = NULL;
        }
        slot = &(*slot)->earlier;
    }
}

/* The posting index only rejects impossible intersections. Other
 * coordinates can still separate two terms. */
static void notify(Pl *p, ReadFamily *r, const Clause *c, PlEditScope scope, bool reserve) {
    uint32_t key = pl_edit_key(c, r->column);
    if (!key || r->linear || (r->predicate->kept & PL_ABSTRACT)) {
        for (uint32_t i = 0; i < r->calls.count; ++i)
            revise_read(p, r->owner, r->calls.items[i].watch, c, scope, reserve);
        return;
    }
    for (;;) {
        uint32_t entry;
        if (cetta_gslt_u32_index_find_v1(&r->postings, key, &entry))
            for (Watch *w = r->calls.items[entry].watch; w; w = w->next)
                revise_read(p, r->owner, w, c, scope, reserve);
        if (!key)
            return;
        key = 0;
    }
}

/* A reader may first subscribe *after* another execution has changed
 * the public state. Until the last pin leaves, the changed rows remain
 * available. Keep just their addresses. If that optional index cannot
 * grow, the two lifetime tests below recover the same differences. */
static void remember(PlPublicEdits *edits, const Clause *c) {
    if (edits->scan)
        return;
    if (edits->count == edits->capacity) {
        size_t n = edits->capacity ? 2 * edits->capacity : 16;
        const Clause **more = n > edits->capacity && n <= SIZE_MAX / sizeof(*more)
                                  ? realloc(edits->items, n * sizeof(*more)) : NULL;
        if (!more) {
            edits->scan = true;
            return;
        }
        edits->items = more;
        edits->capacity = n;
    }
    edits->items[edits->count++] = c;
}

static void visit_readers(Pl *p, Pred *pred, const Clause *c, PlEditScope scope,
                          bool reserve) {
    bool local = scope != PL_DIRECT_EDIT && scope != PL_PUBLISHED_EDIT;
    bool deferred = c && p->transactions && !local && pred->dynamic &&
                    !(pred->marks & PL_NOT_UNDONE) && c->published != UINT64_MAX;
    if (!reserve && deferred && !c->local)
        remember(&p->public_edits, c);
    for (ReadFamily *r = pred->readers; r; r = r->sibling) {
        if (c && !pl_accessible(c, r->scope))
            continue;
        bool own = !r->shared && r->scope == p->owned.scope;
        if ((local && !own) || (scope == PL_PUBLISHED_EDIT && own) ||
            (deferred && r->pinned))
            continue;
        notify(p, r, c, scope, reserve);
    }
}

/* Reserve every matching subscription before publishing any change.
 * A refusal leaves unused cells with their readers for a later edit. */
void pl_reserve_table_additions(Pl *p, Pred *pred, const Clause *c, PlEditScope scope) {
    visit_readers(p, pred, c, scope, true);
}

void pl_table_source_changed(Pl *p, Pred *pred, const Clause *c, PlEditScope scope) {
    visit_readers(p, pred, c, scope, false);
}

void pl_pin_sources(Pl *p) {
    p->journal.base = p->generation;
    p->journal.seen = p->public_edits.count;
    if (p->tables)
        for (ReadFamily *r = p->tables->sources; r; r = r->next)
            if (!r->shared && r->scope == p->owned.scope)
                r->pinned = true;
}

static bool changed_since(uint64_t before, const Clause *c) {
    bool then = c->published <= before && before < c->died;
    return then != pl_committed(c);
}

/* Refresh a transaction's reads when it next sees the public state.
 * Apply only differences visible at its two observation boundaries. */
void pl_refresh_sources(Pl *p, bool keep) {
    Tables *s = p->tables;
    PlPublicEdits *edits = &p->public_edits;
    if (s && s->sources && (edits->scan || p->journal.seen < edits->count)) {
        /* A caller may have validated the old pinned answers *after*
         * the public edit. Replaying a notice is a new observation
         * boundary for the shared footprint validator. */
        ++p->generation;
        if (edits->scan) {
            for (ReadFamily *r = s->sources; r; r = r->next)
                for (Link *i = r->predicate->all.first; i; i = i->next) {
                    const Clause *c = i->clause;
                    if (r->pinned && r->scope == p->owned.scope && !c->local &&
                        changed_since(p->journal.base, c))
                        notify(p, r, c, PL_PUBLISHED_EDIT, false);
                }
        } else {
            for (size_t i = p->journal.seen; i < edits->count; ++i) {
                const Clause *c = edits->items[i];
                if (changed_since(p->journal.base, c))
                    for (ReadFamily *r = c->owner->readers; r; r = r->sibling)
                        if (r->owner == s && r->pinned && r->scope == p->owned.scope)
                            notify(p, r, c, PL_PUBLISHED_EDIT, false);
            }
        }
    }
    if (!p->transactions) {
        free(edits->items);
        *edits = (PlPublicEdits){0};
    }
    if (keep)
        pl_pin_sources(p);
    else if (s)
        for (ReadFamily *r = s->sources; r; r = r->next)
            if (r->scope == p->owned.scope)
                r->pinned = false;
}

/* Only a suffix of private insertions can be removed this way. An
 * intervening deletion or external publication changes a watched
 * revision and prevents restoration. An older stale result remains
 * stale. A successful nested scope leaves its entries to its parent. */
void pl_settle_table_edits(Pl *p, size_t start, bool commit) {
    Tables *s = p->tables;
    if (!s || !p->table_run.has_edits)
        return;
    for (uint32_t i = s->calls.count; i--;) {
        Table *now = s->calls.items[i].table;
        if (now->scope != p->owned.scope || now->writer)
            continue;
        if (now->personal && !p->journal.depth) {
            if (!now->abandoned)
                abandon(s, now);
            continue;
        }
        Table *prior = now;
        while (prior->before_edit && prior->savepoint > start)
            prior = prior->before_edit;
        if (!commit && !now->abandoned && prior != now && prior->abandoned &&
            cetta_producer_footprint_current(prior->reads, p->generation)) {
            abandon(s, now);
            prior->abandoned = false;
            --s->abandoned;
        }
        if (!p->journal.depth)
            now->before_edit = NULL;
    }
    if (!p->journal.depth)
        p->table_run.has_edits = false;
}

/* An abolished child's answers can go away while a surviving result
 * still depends on what that child read. Copy reachable evidence once,
 * including cycles, without retaining its old answer storage. */
typedef struct ReadCopy {
    const CettaProducerFootprint *from;
    CettaProducerFootprint *to;
    struct ReadCopy *next;
} ReadCopy;

static CettaProducerFootprint *copy_reads(Pl *p, Arena *pool, PlMap *copies, ReadCopy **todo,
                                      const CettaProducerFootprint *from) {
    if (!from)
        return NULL;
    void **at = pl_entry(p, copies, from, NULL);
    if (!*at) {
        ReadCopy *item = pl_raw(&p->scratch, sizeof(*item));
        CallReads *node = pl_alloc(pool, sizeof(*node));
        node->predicate = ((const CallReads *)from)->predicate;
        *at = &node->reads;
        *item = (ReadCopy){from, *at, *todo};
        *todo = item;
    }
    return *at;
}

typedef struct NodeCopy {
    const Node *from;
    Node *to;
    struct NodeCopy *next;
} NodeCopy;

/* Copy each remaining justification once, including edges back into
 * the same strongly connected component. */
static Node *copy_condition(Pl *p, Tables *s, PlMap *copies, NodeCopy **todo, const Node *from) {
    if (!from) return NULL;
    void **at = pl_entry(p, copies, from, NULL);
    if (!*at) {
        NodeCopy *item = pl_raw(&p->scratch, sizeof(*item));
        Node *node = pl_raw(&s->storage->arena, sizeof(*node));
        *node = *from;
        node->proofs = NULL;
        *at = node;
        *item = (NodeCopy){from, node, *todo};
        *todo = item;
    }
    return *at;
}

static void copy_proofs(Pl *p, Tables *s, PlMap *copies, NodeCopy *todo,
                        AtomDeepCopySession *transport) {
    while (todo) {
        NodeCopy *item = todo;
        todo = item->next;
        Node *node = item->to;
        node->owner = by_id(s, item->from->owner->id);
        node->earlier = copy_condition(p, s, copies, &todo, item->from->earlier);
        if (!node->owner) pl_exhausted();
        node->goal = atom_deep_copy_session_copy(transport, item->from->goal);
        if (!node->goal) pl_exhausted();
        const Guards *guards = item->from->guards;
        if (guards) {
            void **slot = pl_entry(p, copies, guards, NULL);
            if (!*slot) {
                size_t bytes = sizeof(*guards) + guards->count * sizeof(Branch);
                Guards *copy = pl_raw(&s->storage->arena, bytes);
                memcpy(copy, guards, bytes);
                *slot = copy;
                copy->indexed = false;
                for (size_t i = 0; i < guards->count; ++i) {
                    copy->steps[i].test = copy_condition(p, s, copies, &todo, guards->steps[i].test);
                    if (guards->steps[i].instance &&
                        !(copy->steps[i].instance =
                              atom_deep_copy_session_copy(transport, guards->steps[i].instance)))
                        pl_exhausted();
                }
                node->guards = copy;
            } else
                node->guards = *slot;
        }
        Proof **next = &node->proofs;
        for (const Proof *q = item->from->proofs; q; q = q->next) {
            Proof *copy = *next = new_proof(node, q->count);
            copy->separate = q->separate;
            if (q->instances && !(copy->instances =
                atom_deep_copy_session_copy(transport, q->instances)))
                pl_exhausted();
            for (uint32_t i = 0; i < q->count; ++i) {
                copy->body[i] = q->body[i];
                copy->body[i].node = copy_condition(p, s, copies, &todo, q->body[i].node);
            }
            next = &copy->next;
        }
    }
}

/* Rebuild only between evaluations. Older consumers retain the exact
 * prefix they leased, including across exceptions and untable/1. Completed
 * producers need their records for replay, but no membership index. */
static Tables *repack(Pl *p, Tables *old) {
    Tables *s = calloc(1, sizeof(*s));
    if (!s) pl_exhausted();
    AtomDeepCopySession *volatile transport = NULL;
    ArenaMark mark = arena_mark(&p->scratch);
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        arena_reset(&p->scratch, mark);
        atom_deep_copy_session_free(transport);
        release_tables(s);
        pl_exhausted();
    }
    s->run = &p->table_run;
    cetta_producer_dependencies_init(&s->residuals);
    s->storage = cetta_answer_storage_new(&old->storage->account);
    if (!s->storage) pl_exhausted();
    Arena *a = &s->storage->arena;
    arena_set_block_growth(a, 512);
    /* Calls, answers and read records can share large closed parts.
     * Transfer the family together while the old storage is pinned. */
    transport = atom_deep_copy_session_new(a);
    if (!transport)
        pl_exhausted();
    PlMap copies = {0};
    ReadCopy *todo = NULL;
    NodeCopy *residual = NULL;
    for (uint32_t i = 0; i < old->calls.count; ++i) {
        Tuple row = old->calls.items[i];
        if (row.table->abandoned) continue;
        size_t before = a->live_bytes;
        Atom *call = atom_deep_copy_session_copy(transport, row.tuple);
        if (!call) pl_exhausted();
        uint32_t hash = term_graph_variant_hash(call, p->lists, atom_hash);
        uint32_t first;
        if (!cetta_gslt_u32_index_find_v1(&s->calls.index, hash, &first))
            first = UINT32_MAX;
        Table *fresh = publish(a, &s->calls, call, row.table->predicate, hash, first)->table;
        fresh->storage = s->storage;
        fresh->scope = row.table->scope;
        fresh->shared = row.table->shared;
        fresh->orphan = row.table->orphan;
        s->orphans |= fresh->orphan;
        fresh->id = row.table->id;
        fresh->series = row.table->series;
        fresh->counts = row.table->counts;
        fresh->updated_from = row.table->updated_from;
        fresh->stale = row.table->stale;
        fresh->certain = row.table->certain;
        fresh->inputs = row.table->inputs;
        s->calls.items[fresh->slot].waits = row.waits;
        fresh->presence = copy_condition(p, s, &copies, &residual, row.table->presence);
        fresh->reads = copy_reads(p, a, &copies, &todo, row.table->reads);
        fresh->restart_body = row.table->restart_body;
        fresh->separate_answer = row.table->separate_answer;
        Transfer **tail = &fresh->transfers;
        for (const Transfer *t = row.table->transfers; t; t = t->next) {
            *tail = pl_alloc(a, sizeof(**tail));
            (*tail)->pair = atom_deep_copy_session_copy(transport, t->pair);
            if (!(*tail)->pair)
                pl_exhausted();
            (*tail)->since = t->since;
            (*tail)->series = t->series;
            if (t->source) {
                Watch *w = t->source;
                (*tail)->source = subscribe(p, s, w->predicate, w->goal, w->revision, w->scope, w->shared);
                copy_additions(a, (*tail)->source, w, t->since);
            } else if (t->child) {
                (*tail)->child = (CallReads *)copy_reads(
                    p, a, &copies, &todo, &t->child->reads);
            }
            tail = &(*tail)->next;
        }
        if (fresh->reads) {
            ((CallReads *)fresh->reads)->goal = tuple_value(&s->calls.items[fresh->slot]);
            ((CallReads *)fresh->reads)->owner = fresh;
        }
        for (uint32_t j = 0; j < row.table->answers.count; ++j) {
            Atom *value = atom_deep_copy_session_copy(transport, row.table->answers.items[j].tuple);
            if (!value) pl_exhausted();
            Tuple *answer = append(a, &fresh->answers, value, NULL);
            answer->waits = row.table->answers.items[j].waits;
            answer->seen_before = row.table->answers.items[j].seen_before;
            answer->condition = copy_condition(p, s, &copies, &residual,
                                               row.table->answers.items[j].condition);
        }
        fresh->bytes = a->live_bytes - before;
    }
    publish_handles(s);
    if (residual) {
        copy_proofs(p, s, &copies, residual, transport);
        for (uint32_t i = 0; i < s->calls.count; ++i)
            record_conditions(s, s->calls.items[i].table);
    }
    while (todo) {
        ReadCopy *item = todo;
        todo = item->next;
        CallReads *node = (CallReads *)item->to;
        if (!node->goal &&
            !(node->goal = atom_deep_copy_session_copy(transport, ((const CallReads *)item->from)->goal)))
            pl_exhausted();
        for (const CettaProducerObservation *r = item->from->first; r; r = r->next) {
            CettaProducerObservation *edge = pl_raw(a, sizeof(*edge));
            *edge = *r;
            if (!r->revision) {
                edge->producer = copy_reads(p, a, &copies, &todo, r->producer);
                ((CallReads *)edge->producer)->observed = true;
            } else if (r->revision != &p->generation) {
                /* The revision is the first field of a source watch. */
                const Watch *w = (const Watch *)r->revision;
                Watch *watch = subscribe(p, s, w->predicate, w->goal, w->revision, w->scope, w->shared);
                copy_additions(a, watch, w, r->observed);
                edge->revision = &watch->revision;
            }
            edge->next = item->to->first;
            item->to->first = edge;
        }
    }
    arena_reset(&p->scratch, mark);
    pl_leave(&guard);
    atom_deep_copy_session_free(transport);
    release_tables(old);
    return s;
}

static Tuple *find_variant(Pl *p, Relation *set, Pred *pred, Atom *image,
                           bool waits, uint32_t hash, uint32_t *first) {
    if (!cetta_gslt_u32_index_find_v1(&set->index, hash, first)) {
        *first = UINT32_MAX;
        return NULL;
    }
    for (uint32_t i = *first; i != UINT32_MAX; i = set->items[i].next) {
        Tuple *row = &set->items[i];
        if (pred && (row->table->predicate != pred || row->table->abandoned ||
                     !accessible(p, row->table)))
            continue;
        if (row->waits == waits && pl_variant(p, row->tuple, image))
            return row;
    }
    return NULL;
}

static Atom *read_guard(Pl *, const Node *, Name);

static Atom *condition_term(Pl *p, const Node *node, Atom *instance, bool negative,
                            Name context, bool qualify) {
    /* A head alone cannot distinguish occurrences of the same value
     * on opposite sides of an answer for a different key. */
    if (node->positional && !negative)
        return read_guard(p, node, context);
    Atom *goal = instance ? instance : pl_own_image(p, node->goal);
    Name home = node->owner->predicate->module;
    if (pl_is_system(p, home))
        home = p->system;
    if (qualify || home != context)
        goal = pl_term(p, ":", pl_module_atom(p, home), goal);
    return negative ? pl_term(p, "tnot", goal) : goal;
}

/* Reifying a proof is a read. Only an explicit call_delays scope can
 * mark a group in the enclosing conjunction. */
static Atom *condition_body(Pl *p, size_t base, Name context, bool printing) {
    Atom *body = NULL;
    size_t count;
    PlCondition *items = condition_suffix(p, base, &count);
    for (size_t i = 0; i < count; ++i) {
        const PlCondition *x = &items[i];
        if (!current_condition(p->tables, x->node)) {
            body = pl_symbol_atom(p, "undefined");
            break;
        }
        Name relative = printing && pl_is_system(p, x->node->owner->predicate->module)
                            ? p->system : context;
        Atom *goal = condition_term(p, x->node, x->instance, x->negative, relative,
                                    !printing && x->instance);
        body = body ? pl_term(p, ",", goal, body) : goal;
    }
    return body;
}

Atom *pl_answer_support(Pl *p, bool printing) {
    return p->run.conditioned ? condition_body(p, 0, NULL, printing) : NULL;
}

/* call_delays/2 brackets an ordinary meta-call. Reading a suffix neither
 * consumes its premises nor discards those of an enclosing caller. A position
 * counts from the beginning of the producer, whose branch can go on elsewhere. */
bool pl_read_conditions(Pl *p, const PlCall *call) {
    size_t outer = p->run.producer ? p->run.producer->condition_base : 0;
    if (!call->signature->variant)
        return meet(p, call->args[0], pl_integer_atom(p, p->run.conditioned - outer));
    Atom *start = pl_value(p, call->args[0]);
    Atom *module = pl_value(p, call->args[1]);
    if (!pl_is_int64(start) || start->ground.ival < 0 ||
        (uint64_t)start->ground.ival > p->run.conditioned - outer || module->kind != ATOM_SYMBOL)
        return false;
    size_t base = outer + start->ground.ival;
    Atom *body = condition_body(p, base, pl_module_name(p, module), false);
    if (body && base > outer)
        end_group(p, base);
    return meet(p, call->args[2], body ? body : pl_symbol_atom(p, "true"));
}

/* The value of HEAD that the others of its key are joined with, and HEAD with another. */
static Atom *output_of(Pl *p, const Join *join, Atom *head) {
    if (!join->modes)
        return head->expr.elems[join->column];
    Atom **parts = pl_raw(&p->scratch, join->count * sizeof(*parts));
    for (unsigned i = 0; i < join->count; ++i)
        parts[i] = head->expr.elems[join->columns[i]];
    return pl_term_of(p, "s", parts, join->count);
}
static Atom *replace_output(Pl *p, Atom *head, const Join *join, Atom *value) {
    Arena *pool = &p->run.scan->terms;
    Atom *row = atom_expr_builder_begin(pool, head->expr.len);
    if (!row) pl_exhausted();
    memcpy(row->expr.elems, head->expr.elems, head->expr.len * sizeof(Atom *));
    if (!join->modes)
        row->expr.elems[join->column] = value;
    for (unsigned i = 0; join->modes && i < join->count; ++i)
        row->expr.elems[join->columns[i]] = pl_part(p, value, i);
    if (!(row = atom_expr_builder_finish(pool, row)))
        pl_exhausted();
    return row;
}

/* Expand only the reachable polarities of this result. A negative
 * edge complements both branches. Negation in the returned program
 * applies to an original question, never to an invented table name. */
static Atom *read_guard(Pl *p, const Node *node, Name context) {
    ArenaMark mark = arena_mark(&p->scratch);
    size_t n = node->root | 1u;
    bool *needed = pl_alloc(&p->scratch, (n + 1) * sizeof(*needed));
    Atom **body = pl_alloc(&p->scratch, (n + 1) * sizeof(*body));
    needed[node->root] = true;
    for (size_t i = n; i >= 2; --i) {
        if (!needed[i]) continue;
        const Branch *b = &node->guards->steps[(i >> 1) - 1];
        needed[b->no ^ (i & 1)] = needed[b->yes ^ (i & 1)] = true;
    }
    for (size_t i = 2; i <= n; ++i) {
        if (!needed[i]) continue;
        const Branch *b = &node->guards->steps[(i >> 1) - 1];
        Name relative = pl_is_system(p, b->test->owner->predicate->module) ? p->system : context;
        for (unsigned sign = 0; sign < 2; ++sign) {
            CettaCondition branch = (sign ? b->no : b->yes) ^ (i & 1);
            if (branch == CETTA_NEVER) continue;
            Atom *value = b->instance ? pl_own_image(p, b->instance) : NULL;
            Atom *goal = condition_term(p, b->test, value, sign != 0, relative, false);
            if (branch != CETTA_ALWAYS)
                goal = pl_term(p, ",", goal, body[branch]);
            body[i] = body[i] ? pl_term(p, ";", body[i], goal) : goal;
        }
    }
    Atom *answer = body[node->root];
    arena_reset(&p->scratch, mark);
    return answer;
}

static Atom *read_proof(Pl *p, const Node *node, Atom *head, Name context) {
    if (!node)
        return pl_symbol_atom(p, "true");
    if (node->guards)
        return read_guard(p, node, context);
    Atom **alternatives = NULL;
    size_t count = 0, room = 0;
    for (const Proof *q = node->proofs; q; q = q->next) {
        /* A later binding may have closed a cycle through a premise.
         * Open the outer tuple only. Its children keep their back edges. */
        Atom *frame = q->instances ? pl_open_term(p->run.scan, pl_own_image(p, q->instances)) : NULL;
        if (frame && !meet(p, head, frame->expr.elems[1])) {
            pl_drop(alternatives);
            return NULL;
        }
        Atom *body = NULL;
        for (size_t i = q->count; i; --i) {
            Premise x = q->body[i-1];
            Atom *instance = x.argument ? frame->expr.elems[x.argument + 1] : NULL;
            Name relative = pl_is_system(p, x.node->owner->predicate->module) ? p->system : context;
            Atom *goal = condition_term(p, x.node, instance, x.negative, relative, false);
            body = body ? pl_term(p, ",", goal, body) : goal;
        }
        PUSH_TEMP(alternatives, count, room, body ? body : pl_symbol_atom(p, "true"));
    }
    Atom *result = NULL;
    while (count) {
        Atom *x = alternatives[--count];
        result = result ? pl_term(p, ";", x, result) : x;
    }
    pl_drop(alternatives);
    /* A viable candidate is selected precisely when no earlier candidate
     * is selected. Expand this shared prefix only for a requested proof. */
    for (Node *other = node->earlier; other; other = other->earlier) {
        const Join *join = node->owner->join;
        Atom *value = pl_own_image(p, output_of(p, join, other->goal));
        Atom *better = replace_output(p, pl_value(p, head), join, value);
        Atom *guard = condition_term(p, other, better, true, context, false);
        result = atom_is_symbol(result, "true") ? guard : pl_term(p, ",", guard, result);
    }
    return result;
}

/* Detach the difference between exactly two generations. An earlier
 * listener can reenter propagation or abolish the table. Claim the batch
 * once, before the first callback, and keep no storage pointer in it.
 * The event interface has no place for an unresolved truth condition.
 * Variable restrictions travel with the recalled answer as usual. */
static bool table_additions(Pl *p, const PlCall *call, Table *e) {
    Atom *from = pl_value(p, call->args[1]);
    Atom *list = pl_atom_list(p, NULL, 0, NULL);
    if (!e || !e->updated_from || !pl_is_int64(from) || from->ground.ival < 0 ||
        e->updated_from != (uint64_t)from->ground.ival + 1)
        return meet(p, call->args[2], list);
    for (uint32_t i = e->answers.count; i--;) {
        Tuple *row = &e->answers.items[i];
        if (row->seen_before)
            continue;
        if (row->condition)
            return pl_atom_permission(p, "notify", "conditional_answers",
                                      pl_owner_atom(p, e->predicate));
        Atom *answer = recalled(p, row);
        if (e->inputs)
            answer = visible_call(e, pl_open_term(p->run.scan, answer));
        list = pl_atom_list(p, &answer, 1, list);
    }
    if (!meet(p, call->args[2], list))
        return false;
    e->updated_from = 0;
    return true;
}

/* The same closed-table handles as current_table/2. Reading a proof
 * does not call the predicate again or assume the proof's conditions. */
bool pl_answer_condition(Pl *p, const PlCall *call) {
    Table *e = complete_table(p, call->args[0]);
    if (call->signature->variant)
        return table_additions(p, call, e);
    Atom *context = pl_value(p, call->args[2]);
    if (!e || context->kind != ATOM_SYMBOL || call->position >= e->answers.count)
        return false;
    if (call->position + 1 < e->answers.count)
        pl_further(p, call, call->position + 1);
    Tuple *row = &e->answers.items[call->position];
    Atom *head = recalled(p, row);
    if (e->inputs)
        head = visible_call(e, pl_open_term(p->run.scan, head));
    if (!meet(p, call->args[1], head))
        return false;
    Atom *body = read_proof(p, row->condition, head, pl_module_name(p, context));
    return body && meet(p, call->args[3], body) &&
           (call->signature->arity == 4 ||
            meet(p, call->args[4], pl_integer_atom(p, call->position + 1)));
}

/* A qualified, nonvariable table query looks up the variant itself.
 * The variables of the query are never bound to a more specific call. */
bool pl_table_variant(Pl *p, const PlCall *call) {
    Tables *s = p->tables;
    Atom *module = pl_value(p, call->args[0]), *goal = pl_value(p, call->args[1]);
    unsigned arity;
    Name name = pl_called(p, goal, &arity);
    if (!s || !name || module->kind != ATOM_SYMBOL)
        return false;
    Name caller = pl_module_name(p, module);
    Pred *pred = pl_lookup_procedure(p, caller, name, arity);
    if (!pred && pl_autoloads(p)) {
        /* The defining module may already have calculated the answer
         * without this caller having imported the name yet. */
        Name home = pl_autoload_module(p, caller, name, arity);
        if (home)
            pred = pl_pred_in(p, home, name, arity, false);
    }
    if (!pred || !pred->tabled)
        return false;
    Atom *pair = p->run.delays.service ? pl_with_waiting(p, goal, NULL) : NULL;
    Atom *image = pl_ordered_image(p, pair ? pair : goal);
    uint32_t hash = term_graph_variant_hash(image, p->lists, atom_hash), first;
    Tuple *row = find_variant(p, &s->calls, pred, image, pair != NULL, hash, &first);
    return row && !row->table->writer &&
           meet(p, call->args[2], pl_integer_atom(p, row->table->id));
}

/* Among closed ordinary constructors, variants have the same complete
 * structural hash. A graph may also represent a finite term, and a
 * variable is compared up to renaming. On the first such image rebuild
 * once with the common unfolding key, before probing the mixed family.
 * The old order and the keys of every open reader stay unchanged. */
static void generalize_keys(Pl *p, Relation *set) {
    CettaGsltU32IndexV1 index = {0};
    ArenaMark mark = arena_mark(&p->scratch);
    uint32_t *next = set->count ? pl_raw(&p->scratch, set->count * sizeof(*next)) : NULL;
    for (uint32_t j = 0; j < set->count; ++j) {
        uint32_t hash = term_graph_variant_hash(set->items[j].tuple, p->lists, atom_hash), first;
        if (cetta_gslt_u32_index_find_v1(&index, hash, &first)) {
            next[j] = next[first];
            next[first] = j;
        } else {
            if (cetta_gslt_u32_index_insert_unique_v1(&index, hash, j) !=
                CETTA_GSLT_U32_INDEX_INSERTED_V1) {
                cetta_gslt_u32_index_free_v1(&index);
                pl_exhausted();
            }
            next[j] = UINT32_MAX;
        }
    }
    for (uint32_t j = 0; j < set->count; ++j)
        set->items[j].next = next[j];
    arena_reset(&p->scratch, mark);
    cetta_gslt_u32_index_free_v1(&set->index);
    set->index = index;
    set->general_keys = true;
}

/* A pure step may pass parts of an earlier answer straight back to
 * its owner. Reuse only subgraphs already closed in that very arena. */
static Atom *extend_storage(Arena *pool, Atom *image) {
    AtomDeepCopySession *copy = atom_deep_copy_session_new(pool);
    if (!copy)
        return NULL;
    bool ready = atom_deep_copy_session_loan_arenas(copy, &pool->identity, 1);
    Atom *out = ready ? atom_deep_copy_session_copy(copy, image) : NULL;
    atom_deep_copy_session_free(copy);
    return out;
}

static Tuple *insert(Pl *p, Tables *s, Relation *set, Pred *pred, Atom *goal,
                     bool waits, bool at_limit, bool *fresh) {
    Atom *image = pl_ordered_image(p, goal);
    if (waits)
        image = pl_open_term(p->run.scan, image);
    if (!pred && !set->general_keys &&
        (atom_has_vars(image) || !(image->structural_facts & ATOM_STRUCTURAL_FACTS_VALID) ||
         atom_structural_has_rational(image)))
        generalize_keys(p, set);
    uint32_t first;
    uint32_t hash = pred || set->general_keys
                        ? term_graph_variant_hash(image, p->lists, atom_hash) : atom_hash(image);
    Tuple *found = find_variant(p, set, pred, image, waits, hash, &first);
    if (found) {
        *fresh = false;
        return found;
    }
    if (at_limit)
        return NULL;
    Arena *a = &s->storage->arena;
    size_t before = a->live_bytes;
    Atom *owned = !pred && p->run.producer->current->linear && !set->general_keys
                      ? extend_storage(a, image) : atom_deep_copy(a, image);
    if (!owned)
        pl_exhausted();
    if (pred && p->next_table == INT64_MAX) pl_exhausted();
    Tuple *item = publish(a, set, owned, pred, hash, first);
    item->waits = waits;
    if (pred) {
        item->table->storage = s->storage;
        item->table->bytes = a->live_bytes - before;
        item->table->inputs = waits;
        item->table->id = p->next_table++;
        item->table->series = item->table->id;
        Table *e = item->table;
        e->scope = p->owned.scope;
        s->run->produced = true;
        e->personal = (pred->kept & PL_SHARED) && is_current(e) && p->journal.depth;
        e->shared = (pred->kept & PL_SHARED) && !e->personal;
        if (e->personal)
            s->run->has_edits = true;
        if (!p->run.producer) {
            cetta_producer_dependencies_init(&s->run->dependencies);
            s->run->first = e->slot;
            s->run->frontier = before;
        }
        e->writer = p->run.producer ? p->run.producer->requested->writer : e;
        ++s->building;
    }
    *fresh = true;
    return item;
}

static bool schedule(void *ctx, size_t index) {
    Tables *s = ctx;
    Table *e = s->calls.items[s->run->open.items[index].entry].table;
    if (!e->queued && !e->abandoned && !e->limited) {
        e->queued = true;
        e->pending = s->run->pending;
        s->run->pending = e;
    }
    return true;
}

static bool variant(void *ctx, Atom *left, Atom *right) {
    return pl_variant(ctx, left, right);
}
static uint32_t variant_hash(void *ctx, Atom *key) {
    Pl *p = ctx;
    uint32_t hash = term_graph_variant_hash(key, p->lists, atom_hash);
    return hash ? hash : 1;
}

/* Project the input coordinates together so variable sharing across
 * positions remains part of the key. */
static Atom *inputs(Arena *pool, Atom *tuple, const Join *join) {
    size_t n = tuple->expr.len - join->count;
    if (n == 1) return tuple->expr.elems[0];
    Atom *key = atom_expr_builder_begin(pool, n);
    if (!key) pl_exhausted();
    size_t from = 0, to = 0;
    for (unsigned i = 0; i <= join->count; ++i) {
        size_t end = i == join->count ? tuple->expr.len : join->modes ? join->columns[i] : join->column;
        memcpy(key->expr.elems + to, tuple->expr.elems + from, (end - from) * sizeof(Atom *));
        to += end - from;
        from = end + 1;
    }
    Atom *result = atom_expr_builder_finish(pool, key);
    if (!result) pl_exhausted();
    return result;
}

/* A mode-directed table groups answers by the non-output arguments.
 * Conditions reachable through those arguments belong to the key.
 * A condition only on the output belongs to the selected value. */
static Atom *input_key(Pl *p, Table *e, Atom *image, Atom *projection) {
    Atom *key = inputs(p->heap, image, e->join);
    if (e->inputs)
        key = pl_term(p, "-", key, pl_value(p, projection)->expr.elems[2]);
    if (p->run.delays.service && atom_has_vars(key)) {
        Atom *waits = pl_waiting_for(p, key);
        if (waits) {
            /* The arity distinguishes the extra coordinate from any
             * value the caller can put in an ordinary argument. */
            size_t n = key->expr.len;
            Atom *more = atom_expr_builder_begin(p->heap, n + 1);
            if (!more) pl_exhausted();
            memcpy(more->expr.elems, key->expr.elems, n * sizeof(Atom *));
            more->expr.elems[n] = waits;
            key = atom_expr_builder_finish(p->heap, more);
            if (!key) pl_exhausted();
        }
    }
    return pl_ordered_image(p, key);
}

/* A mode-directed table maps a key to a value. The key and value
 * have independent renamings. Within a value, repeated variables and
 * the goals delayed on them share a single renaming as usual. */
static Atom *with_output(Pl *p, Table *e, Atom *projection, Atom *value) {
    Atom *head = pl_value(p, visible_call(e, projection));
    Atom *row = replace_output(p, head, e->join, value);
    return e->inputs ? pl_term(p, "-", row, projection->expr.elems[2]) : row;
}

static bool start_join(Pl *p, Table *e, Goal *g, Join *join, Tuple *prior, Atom *projection) {
    Atom *previous = pl_value(p, recalled(p, prior));
    Atom *left = output_of(p, join, pl_value(p, visible_call(e, previous)));
    Atom *right = output_of(p, join, pl_value(p, visible_call(e, projection)));
    Atom **results = pl_raw(&p->scratch, join->count * sizeof(*results));
    for (unsigned i = 0; i < join->count; ++i)
        results[i] = pl_new_variable(p, &p->run.scan->terms, &(PlMade){0});
    Atom *result = join->modes ? pl_term_of(p, "s", results, join->count) : *results;
    Atom *call = join->modes ? pl_term(p, "$join_outputs", join->modes, left, right, result)
                             : pl_term(p, join->predicate, left, right, result);
    if (join->module)
        call = pl_term(p, ":", pl_symbol_atom(p, join->module), call);
    size_t cut = p->run.depth;
    Goal *save = pl_goal(p, TABLE_JOIN, NULL, g->handler, cut);
    Goal *commit = pl_goal(p, COMMIT, save, g->handler, cut);
    save->capture = with_output(p, e, projection, result);
    p->run.todo = pl_syntax_goal(p, call, commit, cut);
    return true;
}

static bool refuse_selection(Pl *p, Table *e) {
    p->context = e->predicate->name;
    p->context_arity = e->predicate->arity;
    return pl_atom_permission(p, "aggregate", "conditional_answers", pl_owner_atom(p, e->predicate));
}

/* An arithmetic expression can arrive through a variable, even one
 * bound by a preceding equation in the observer. Check at the point
 * of use, before sampling the clock or advancing the random stream. */
bool pl_table_allows_sample(Pl *p) {
    Producer *reader = p->run.producer;
    if (!reader)
        return true;
    for (size_t i = reader->condition_base; i < p->run.conditioned; ++i) {
        Node *node = p->run.conditions[i].node;
        if (node && node->owner->guarded_values && node->owner->rank != UINT32_MAX)
            return refuse_selection(p, node->owner);
    }
    return true;
}

static FoldPath *branch_path(const Pl *p, const Producer *reader) {
    for (size_t d = p->run.depth; d >= reader->depth; --d) {
        const Goal *saved = p->run.choices[d - 1].resume;
        if (saved && saved->op == RESTORE_ATOMS && saved->fold_path)
            return saved->fold_path;
    }
    return &reader->current->fold->root;
}

/* A position remains stable until the component closes. Distinguish
 * the replacement row of an aggregate from the row that it supersedes. */
static FoldPath *read_path(Pl *p, const Producer *reader, const Table *source, uint32_t row) {
    FoldPath *from = branch_path(p, reader);
    FoldReads *fold = reader->current->fold;
    Arena *pool = &reader->current->storage->arena;
    if (!from->more) {
        FoldChildren *c = pl_alloc(pool, sizeof(*c));
        c->next = fold->children;
        from->more = fold->children = c;
    }
    FoldChildren *c = from->more;
    uint64_t key = (uint64_t)source->slot << 32 | row;
    uint32_t at;
    if (cetta_record_find(&c->edges, key, &at))
        return c->paths[at];
    at = c->edges.count;
    if (at == c->capacity)
        c->paths = pl_grow(c->paths, &c->capacity, sizeof(*c->paths), false);
    c->paths[at] = pl_alloc(pool, sizeof(FoldPath));
    if (cetta_record_append(&c->edges, key) != CETTA_GSLT_U32_INDEX_INSERTED_V1)
        pl_exhausted();
    return c->paths[at];
}

static bool new_contribution(Pl *p, Table *e) {
    FoldPath *path = branch_path(p, p->run.producer);
    if (path->round != e->fold->round) {
        path->round = e->fold->round;
        path->seen = 0;
    }
    if (path->seen == SIZE_MAX)
        pl_exhausted();
    if (++path->seen <= path->delivered)
        return false;
    path->delivered = path->seen;
    return true;
}

static bool feedback_domain(Pl *p, Feedback domain, Atom *image, const Join *join) {
    if (image->kind != ATOM_EXPR || atom_has_vars(image))
        return false;
    Atom *x = output_of(p, join, image);
    if (domain == LIST_FEEDBACK) {
        PlListWalk walk = pl_walk_list(x);
        return pl_list_end(p, &walk) == PL_LIST_END;
    }
    return domain != INTEGER_FEEDBACK || pl_is_int64(x) || pl_is_bigint(x);
}

/* A restraint is itself an open premise. Its definition must be able
 * to produce that premise even under a global zero-answer limit. */
static bool restraint_premise(const Pl *p, const Pred *pred) {
    return pl_is_system(p, pred->module) &&
           ((!pred->arity && (!strcmp(pred->name, "radial_restraint") ||
                              !strcmp(pred->name, "answer_count_restraint") ||
                              !strcmp(pred->name, "undefined"))) ||
            (pred->arity == 1 && !strcmp(pred->name, "tabled_call")));
}

static Atom *table_tripwire(Pl *p, Name wire, Atom *context, Name action) {
    Atom *goal = pl_term(p, "$table_tripwire", pl_symbol_atom(p, wire), context,
                          pl_symbol_atom(p, action ? action : "error"));
    return pl_term(p, ":", pl_symbol_atom(p, "system"), goal);
}

/* A duplicate may strengthen the support of an existing row. Test
 * identity with the table's own key relation before counting it. */
static bool count_reached(Pl *p, Table *e) {
    if (e->limited || (!e->predicate->limits && !p->table_limits_set))
        return false;
    uint64_t bound = e->predicate->limits ? e->predicate->limits->count : 0;
    if (!bound)
        bound = pl_table_limit(p, "max_answers_for_subgoal");
    return bound && bound - 1 == e->answers.count && !restraint_premise(p, e->predicate);
}

static bool count_tripwire(Pl *p, Table *e, Goal *g) {
    Name action = e->predicate->limits && e->predicate->limits->count ? "bounded_rationality"
                      : pl_flag_atom(p, "max_answers_for_subgoal_action");
    if (action && !strcmp(action, "bounded_rationality")) {
        /* Discard the overflowing derivation through ordinary scoped
         * cleanup. The producer's finishing choice restores its entry
         * substitutions before the conditional remainder is added. */
        e->limited = e->remainder = true;
        p->run.todo = pl_goal(p, REJECT, NULL, g->handler, p->run.producer->depth);
    } else {
        Atom *goal = table_tripwire(p, "max_answers_for_subgoal", pl_table_atom(p, e->id), action);
        Goal *again = pl_goal(p, TABLE_SAVE, NULL, g->handler, g->cut);
        again->asked = again->fixed = true;
        again->capture = g->capture;
        p->run.todo = pl_call_atom(p, goal, again, g->handler, p->run.depth);
    }
    return p->run.todo != NULL;
}

/* There are answers for the read R. Its reader gets them in its next round. */
static void has_arrived(Reading *r) {
    Table *target = r->target;
    r->waiting = true;
    r->later = NULL;
    if (target->last_arrival)
        target->last_arrival->later = r;
    else
        target->arrivals = r;
    target->last_arrival = r;
}

static bool insert_answer(Pl *p, Tables *s, Table *e, Goal *g) {
    Join *join = e->join;
    if (g->op == TABLE_SAVE && (e->predicate->kept & PL_MONOTONIC)) {
        if (!p->run.producer->forwarded)
            e->separate_answer = true;
        p->run.producer->forwarded = false;
        if (e->fold || (e->join && waits_within(p, g->capture)) ||
            p->run.conditioned != p->run.producer->condition_base)
            e->restart_body = true;
    }
    if (g->op == TABLE_SAVE && e->fold && !new_contribution(p, e))
        return false;
    bool fresh;
    if (!join) {
        Atom *pair = p->run.delays.service ? pl_with_waiting(p, g->capture, NULL) : NULL;
        bool limit = !g->asked && count_reached(p, e);
        Tuple *row = insert(p, s, &e->answers, NULL, pair ? pair : g->capture, pair != NULL,
                            limit, &fresh);
        if (!row)
            return count_tripwire(p, e, g);
        if (!fresh)
            ++e->counts.duplicates;
        Atom *head = visible_call(e, g->capture);
        justify(p, e, row, head, head, fresh);
    } else {
        Arena *pool = &s->storage->arena;
        if (!e->latest)
            e->latest = pl_alloc(pool, sizeof(*e->latest));
        Atom *capture = g->capture;
        Atom *head = pl_value(p, visible_call(e, capture));
        Atom *value = output_of(p, join, head);
        value = join->modes ? pl_value(p, value) : pl_scan_resolve(p, value);
        if (g->op == TABLE_SAVE && atom_has_vars(value))
            capture = with_output(p, e, capture, pl_copy_waiting(p, value, false));
        Atom *waits = p->run.delays.service ? pl_with_waiting(p, capture, NULL) : NULL;
        Atom *packet = pl_ordered_image(p, waits ? waits : capture);
        if (waits)
            packet = pl_open_term(p->run.scan, packet);
        Atom *projection = waits ? packet->expr.elems[1] : packet;
        Atom *image = e->inputs ? visible_call(e, pl_open_term(p->run.scan, projection)) : projection;
        if (image->kind != ATOM_EXPR)
            return pl_error(p, "representation_error", "cyclic_term", NULL);
        Atom *key = input_key(p, e, image, projection);
        uint32_t hash = variant_hash(p, key);
        CettaAnswerSlot *slot = cetta_answer_index_find(e->latest, key, hash, variant, p);
        bool conditional = p->run.conditioned > p->run.producer->condition_base;
        bool competing = false;
        /* A selection with conditions is settled as a whole. Whoever reads it sees all of it. */
        e->whole |= conditional;
        if (slot) {
            Tuple *prior = &e->answers.items[slot->position];
            /* The callback sees each input proof, even when both terms
             * are identical. Only its result can be an unchanged state.
             * The built-in selectors are idempotent on equal operands. */
            if ((join->kind != USER_JOIN || (g->op == TABLE_JOIN && !conditional)) &&
                (!prior->condition || slot->position + 1 == e->answers.count) &&
                prior->waits == (waits != NULL) && pl_variant(p, packet, prior->tuple)) {
                if (prior->condition)
                    justify(p, e, prior, visible_call(e, capture), head, false);
                ++e->counts.duplicates;
                return false;
            }
            competing = slot->count > 1 || prior->condition || conditional;
            if (join->kind == USER_JOIN) {
                if (!competing && g->op == TABLE_SAVE)
                    return start_join(p, e, g, join, prior, capture);
                /* An open result of the callback itself is not a new
                 * input. Its support cannot justify folding it again. */
                if (competing && g->op == TABLE_JOIN)
                    return refuse_selection(p, e);
            } else if (slot->count == 1 && !prior->condition) {
                if (join->kind == FIRST_VALUE)
                    return false;
                Atom *prev = stored_head(p, e, prior);
                Atom *a = output_of(p, join, image), *b = output_of(p, join, prev);
                if (!conditional || (!atom_has_vars(a) && !atom_has_vars(b))) {
                    int cmp = pl_compare_images(p, a, b);
                    if (join->kind == MINIMUM ? cmp >= 0 : cmp <= 0)
                        return false;
                }
            }
            if (competing && e->read_values)
                return refuse_selection(p, e);
        }
        Atom *owned = atom_deep_copy(pool, packet);
        if (!owned) pl_exhausted();
        uint32_t at = e->answers.count;
        Tuple *answer = append(pool, &e->answers, owned, NULL);
        answer->waits = waits != NULL;
        if (competing) {
            /* Completed readers have no need of old supersessions. For
             * this key keep candidates in reverse occurrence order until
             * the support of each proof has been evaluated. */
            answer->next = slot->position;
            ++slot->count;
            e->contested = true;
        } else if (slot) {
            e->answers.items[slot->position].next = at;
        } else {
            Atom *held = waits || e->inputs ? atom_deep_copy(pool, key) : inputs(pool, owned, join);
            if (!held) pl_exhausted();
            slot = cetta_answer_index_append(pool, e->latest, held, hash, variant_hash, p);
            if (!slot) pl_exhausted();
        }
        slot->position = at;
        justify(p, e, answer, visible_call(e, capture), head, true);
        /* A direct self-read needs no new round while every new value
         * remains in the domain of its idempotence law. Outside that
         * domain it gets them like any other, including the type errors. */
        if (e->feedback && (waits || !feedback_domain(p, e->feedback, image, join))) {
            e->feedback = NO_FEEDBACK;
            for (Reading *r = e->readings; r; r = r->also)
                if (r->direct) {
                    r->direct = r->waiting = false;
                    e->growing_inputs = true;
                    if (!cetta_producer_dependencies_link(&s->run->dependencies, e->rank, e->rank))
                        pl_exhausted();
                }
            schedule(s, e->rank);
        }
        fresh = true;
    }
    if (fresh && !cetta_producer_dependencies_readers(
                     &s->run->dependencies, e->rank, schedule, s))
        pl_exhausted();
    for (Reading *r = fresh ? e->readings : NULL; r; r = r->also)
        if (!r->waiting)
            has_arrived(r);
    /* A closed question has only one possible substitution. A proof
     * with outstanding conditions cannot end this search, as a later
     * clause may discharge them. A nonground question keeps all rows. */
    if (e->certain && !e->inputs && !join && !atom_has_vars(s->calls.items[e->slot].tuple)) {
        e->limited = true;
        if (g->cut && p->run.depth > p->run.producer->depth) {
            p->run.todo = pl_goal(p, REJECT, NULL, g->handler, p->run.producer->depth);
            return true;
        }
    }
    return false;
}

/* Whether a variable of the question has a value in the answer with an argument of more than
 * MOST compounds. The question itself may be large. */
static bool oversized_answer(Pl *p, Atom *question, Atom *answer, uint64_t most) {
    typedef struct {
        Atom *asked, *found;
    } Pair;
    Pair *todo = NULL;
    size_t n = 0, cap = 0;
    bool more = false;
    PUSH_TEMP(todo, n, cap, ((Pair){question, answer}));
    while (n && !more) {
        Pair at = todo[--n];
        if (at.asked->kind == ATOM_VAR) {
            more = pl_oversized(p, at.found, most);
            continue;
        }
        if (!atom_has_vars(at.asked))
            continue;
        Atom *found = pl_value(p, at.found);
        /* An open rational term is left to the comparison of the values. */
        more = at.asked->kind != ATOM_EXPR || found->kind != ATOM_EXPR ||
               found->expr.len != at.asked->expr.len;
        for (uint32_t i = 1; !more && i < found->expr.len; ++i)
            PUSH_TEMP(todo, n, cap, ((Pair){at.asked->expr.elems[i], found->expr.elems[i]}));
    }
    pl_drop(todo);
    return more;
}

static bool restrain_answer(Pl *p, Table *e, Goal *g, Atom *question, uint64_t bound) {
    Name action = pl_flag_atom(p, "max_table_answer_size_action");
    Goal *save = pl_goal(p, TABLE_SAVE, NULL, g->handler, g->cut);
    save->fixed = true;
    save->capture = pl_new_variable(p, &p->run.scan->terms, &(PlMade){0});
    Atom *test = pl_term(p, "$table_substitution", pl_integer_atom(p, (int64_t)(bound - 1)),
                         pl_symbol_atom(p, action ? action : "error"), pl_table_atom(p, e->id),
                         question, g->capture, save->capture);
    test = pl_term(p, ":", pl_symbol_atom(p, "system"), test);
    p->run.todo = pl_call_atom(p, test, save, g->handler, p->run.depth);
    return p->run.todo != NULL;
}

static bool save_answer(Pl *p, Tables *s, Table *e, Goal *g) {
    Goal resolved;
    if (g->op == TABLE_SAVE && g->cut) {
        if (g->fixed) {
            resolved = *g;
            resolved.capture = pl_value(p, g->capture);
            g = &resolved;
        } else if (!e->limited && (p->table_limits_set || e->predicate->limits) &&
                   !restraint_premise(p, e->predicate)) {
            uint64_t bound = e->predicate->limits ? e->predicate->limits->answer : 0;
            if (!bound)
                bound = pl_table_limit(p, "max_table_answer_size");
            Atom *question = bound ? pl_own_image(p, s->calls.items[e->slot].tuple) : NULL;
            if (question && oversized_answer(p, question, g->capture, bound - 1))
                return restrain_answer(p, e, g, question, bound);
        }
    }
    size_t before = e->storage->arena.live_bytes;
    bool more = insert_answer(p, s, e, g);
    e->bytes += e->storage->arena.live_bytes - before;
    return more;
}

typedef struct {
    Atom *value;
    Tuple *row;
} Candidate;

/* Inspect the resolved definition and both exits of a comparison
 * before applying a join to any hypothetical pair. */
typedef struct {
    Term *expression;
    Term *alternative;
    const Code *test;
    const Code *prefix;
    uint32_t slots;
    Feedback domain;
    bool arithmetic, add;
} PureJoin;

static bool join_input(Term *t, unsigned slot) {
    return pl_tag(t) == VARIABLE && pl_variable_id(t) == slot;
}

/* Slots zero and one are the operands, two is the result. A local
 * calculation may only use inputs of the right type and earlier keys. */
static bool pure_expression(Pl *p, Term *expression, bool arithmetic,
                            unsigned first_input, unsigned end) {
    typedef struct Part {
        struct Part *next;
        Term *term;
    } Part;
    Part first = {NULL, expression}, *parts = &first;
    PlMap visited = {0};
    while (parts) {
        Term *t = parts->term;
        parts = parts->next;
        if (pl_tag(t) == VARIABLE) {
            uint64_t id = pl_variable_id(t);
            if (id == 2 || id < first_input || id >= end)
                return false;
            continue;
        }
        if (!pl_arity(t)) {
            if (arithmetic && pl_tag(t) != INTEGER && pl_tag(t) != PL_BIGINT)
                return false;
            continue;
        }
        if (arithmetic && !has(t, "+", 2) && !has(t, "-", 2) && !has(t, "*", 2) &&
            !has(t, "min", 2) && !has(t, "max", 2) && !has(t, "-", 1) &&
            !has(t, "+", 1) && !has(t, "abs", 1))
            return false;
        if (!pl_first_visit(p, &visited, t, NULL))
            continue;
        for (unsigned j = pl_arity(t); j; --j) {
            Part *entry = pl_raw(&p->scratch, sizeof(*entry));
            *entry = (Part){parts, raw_arg(t, j - 1)};
            parts = entry;
        }
    }
    return true;
}

static bool length_key(Pl *p, const Code *goal, unsigned operand, unsigned key) {
    if (goal->op != CALL || goal->supply.kind != PL_SUPPLY_PROCEDURE ||
        !has(goal->term, "length", 2) || !join_input(raw_arg(goal->term, 0), operand) ||
        !join_input(raw_arg(goal->term, 1), key))
        return false;
    Pred *entry = goal->declaration;
    Pred *actual = pl_sought_procedure(p, entry, false);
    return entry->builtin && entry->builtin->holds == pl_length &&
           (!actual || (!pl_settles(actual) && !actual->wrapping));
}

/* Either orientation of the equation can return an input to the
 * fresh output. No other variable is assigned on this branch. */
static Term *selected_operand(const Code *branch) {
    if (branch->op != UNIFY)
        return NULL;
    Term *a = raw_arg(branch->term, 0), *b = raw_arg(branch->term, 1);
    Term *value = join_input(a, 2) ? b : join_input(b, 2) ? a : NULL;
    return value && (join_input(value, 0) || join_input(value, 1)) ? value : NULL;
}

/* A pure choice between the two inputs is idempotent independently of
 * the test. The test itself must be defined over the observed keys.
 * The ordinary comparison decides ties in the specified direction. */
static bool selector(Pl *p, const Code *body, PureJoin *out) {
    if (body->op != EITHER || body->left->op != IF)
        return false;
    const Code *test = body->left->left;
    Term *t = test->term;
    bool numbers = test->op == ARITHMETIC && !has(t, "is", 2);
    if (!numbers && !(pl_static_term(test) &&
          (test->op == IDENTICAL || test->op == DISTINCT ||
           has(t, "@<", 2) || has(t, "@>", 2) || has(t, "@=<", 2) || has(t, "@>=", 2))))
        return false;
    for (unsigned i = 0; i < 2; ++i) {
        Term *key = raw_arg(t, i);
        unsigned first = out->domain == LIST_FEEDBACK ? 3 : 0;
        if (numbers ? !pure_expression(p, key, true, first, out->slots)
                    : pl_tag(key) != VARIABLE || pl_variable_id(key) == 2 ||
                      pl_variable_id(key) >= out->slots)
            return false;
    }
    Term *yes = selected_operand(body->left->right), *no = selected_operand(body->right);
    if (!yes || !no)
        return false;
    out->expression = yes;
    out->alternative = no;
    out->test = test;
    if (numbers && out->domain == CLOSED_FEEDBACK)
        out->domain = INTEGER_FEEDBACK;
    return true;
}

static bool pure_join(Pl *p, const Join *join, PureJoin *out) {
    if (join->modes)
        return false;
    Pred *pred = pl_lookup_procedure(p, join->module, join->predicate, 3);
    if (!pred || !pred->defined) {
        const PlSignature *op = pl_signature(p, join->predicate, 3);
        if (!op || op->holds != pl_plus)
            return false;
        *out = (PureJoin){.add = true, .arithmetic = true};
        return true;
    }
    if (pred->enclosed || pred->tabled || pred->wrapping || pred->matches || pred->dynamic ||
        pred->meta_arguments || pred->all.count != 1 || (pred->marks & PL_DET))
        return false;
    Clause *c = pred->all.first->clause;
    if (!pl_present(p, c) || c->context != pred->module || c->neck != PL_UNIFIES ||
        !join_input(raw_arg(c->head, 0), 0) || !join_input(raw_arg(c->head, 1), 1))
        return false;
    Term *result = raw_arg(c->head, 2);
    const Code *body = c->code;
    *out = (PureJoin){.domain = CLOSED_FEEDBACK, .slots = 3};
    if (body->op != SUCCEED && !join_input(result, 2))
        return false;
    if (body->op == BOTH && length_key(p, body->left, 0, 3)) {
        if (body->right->op != BOTH || !length_key(p, body->right->left, 1, 4))
            return false;
        out->domain = LIST_FEEDBACK;
        out->slots = 5;
        body = body->right->right;
    }
    /* Check every key before evaluating the first one. Each assignment
     * extends the private frame by exactly one previously unseen slot. */
    unsigned first = out->domain == LIST_FEEDBACK ? 3 : 0;
    out->prefix = body;
    while (body->op == BOTH) {
        const Code *step = body->left;
        if (step->op != ARITHMETIC || !has(step->term, "is", 2) ||
            out->slots >= c->slots || !join_input(raw_arg(step->term, 0), out->slots) ||
            !pure_expression(p, raw_arg(step->term, 1), true, first, out->slots))
            return false;
        if (!first)
            out->domain = INTEGER_FEEDBACK;
        ++out->slots;
        body = body->right;
    }
    if (body->op == EITHER)
        return selector(p, body, out);
    if (first)
        return false;
    bool arithmetic = body->op == ARITHMETIC;
    if (body->op != SUCCEED) {
        if (!(arithmetic ? has(body->term, "is", 2) : body->op == UNIFY) ||
            !join_input(raw_arg(body->term, 0), 2))
            return false;
        result = raw_arg(body->term, 1);
    } else if (out->slots != 3)
        return false;
    if (!pure_expression(p, result, arithmetic, 0, out->slots))
        return false;
    out->expression = result;
    out->arithmetic = arithmetic;
    return true;
}

static Atom *combine(Pl *p, const PureJoin *join, Atom *left, Atom *right) {
    if ((join->arithmetic || join->domain == INTEGER_FEEDBACK) &&
        ((!pl_is_int64(left) && !pl_is_bigint(left)) ||
         (!pl_is_int64(right) && !pl_is_bigint(right))))
        return NULL;
    if (join->add)
        return pl_evaluated(p, pl_term(p, "+", left, right));
    unsigned count = join->slots;
    PlFrame *f = pl_alloc(&p->scratch, sizeof(*f) + count * sizeof(Atom *));
    f->count = count;
    f->slots[0] = left;
    f->slots[1] = right;
    bool lengths = join->domain == LIST_FEEDBACK;
    if (lengths)
        for (unsigned j = 0; j < 2; ++j) {
            PlListWalk walk = pl_walk_list(f->slots[j]);
            if (pl_list_end(p, &walk) != PL_LIST_END || walk.count > INT64_MAX)
                return NULL;
            f->slots[3+j] = pl_integer_atom(p, (int64_t)walk.count);
        }
    const Code *step = join->prefix;
    for (unsigned j = lengths ? 5 : 3; j < count; ++j, step = step->right) {
        Term *rhs = raw_arg(step->left->term, 1);
        if (!(f->slots[j] = pl_frame_evaluated(p, rhs, f)))
            return NULL;
    }
    if (join->test) {
        bool choose = pl_run_direct(p, join->test, f);
        return p->error ? NULL :
               f->slots[pl_variable_id(choose ? join->expression : join->alternative)];
    }
    return join->arithmetic ? pl_frame_evaluated(p, join->expression, f)
                            : pl_frame_atom(p, &p->run.scan->terms, join->expression, f);
}

typedef struct Question {
    struct Question *previous;
    Node *node;
    Atom *instance;
    uint32_t number;
} Question;

typedef struct {
    CettaConditionGraph graph;
    PlMap tests, imported, instances;
    Question *last;
} Conditions;

typedef struct {
    CettaAnswerIndex keys;
    CettaConditionFamily family;
} Instances;

static void *temporary_nodes(void *context, size_t bytes) {
    Pl *p = context;
    return pl_raw(&p->scratch, bytes);
}

static CettaCondition checked_condition(CettaCondition edge) {
    if (edge == CETTA_CONDITION_FAILED)
        pl_exhausted();
    return edge;
}

static CettaCondition renamed(const CettaCondition *map, CettaCondition edge) {
    return map[edge >> 1] ^ (edge & 1);
}

static Question *new_question(Pl *p, Conditions *c, Node *source, Atom *instance) {
    uint32_t number = c->last ? c->last->number + 1 : 1;
    if (!number)
        pl_exhausted();
    Question *item = pl_raw(&p->scratch, sizeof(*item));
    *item = (Question){c->last, source, instance, number};
    c->last = item;
    return item;
}

/* For a completed variant with one unrestricted answer, asking if
 * that row has any witness is asking whether its table is nonempty.
 * Attributes and other answers can distinguish the two questions. */
static Node *only_witness(Pl *p, Table *owner) {
    if (owner->rank != UINT32_MAX || owner->answers.count != 1 || owner->inputs)
        return NULL;
    Tuple *row = &owner->answers.items[0];
    if (row->waits || !row->condition)
        return NULL;
    Atom *goal;
    if (owner->presence) {
        goal = owner->presence->goal;
    } else {
        Relation *calls = &p->tables->calls;
        if (owner->slot >= calls->count || calls->items[owner->slot].table != owner)
            return NULL;
        goal = tuple_value(&calls->items[owner->slot]);
    }
    return pl_variant(p, row->condition->goal, goal) ? row->condition : NULL;
}

static CettaCondition question(Pl *p, Conditions *c, Node *source, Atom *instance) {
    Table *owner = source->owner;
    if (source == owner->presence) {
        Node *only = only_witness(p, owner);
        if (only)
            source = only;
    }
    /* Use the same questions when a later selection reads an earlier
     * one. The compact graphs contain only leaf questions. Import each
     * once, combining the cofactors in the new question order. */
    const Guards *g = source->guards;
    if (g) {
        void **entry = pl_entry(p, &c->imported, g, NULL);
        CettaCondition *translated = *entry;
        if (!translated) {
            translated = pl_raw(&p->scratch, (g->count + 1) * sizeof(*translated));
            translated[0] = CETTA_NEVER;
            for (size_t i = 0; i < g->count; ++i) {
                Branch b = g->steps[i];
                CettaCondition bit = question(p, c, b.test, b.instance);
                CettaCondition yes = checked_condition(cetta_condition_and(
                    &c->graph, bit, renamed(translated, b.yes)));
                CettaCondition no = checked_condition(cetta_condition_and(
                    &c->graph, cetta_condition_not(bit), renamed(translated, b.no)));
                translated[i + 1] = checked_condition(cetta_condition_or(&c->graph, no, yes));
            }
            *entry = translated;
        }
        return renamed(translated, source->root);
    }
    /* A general table answer can be used at many distinct instances.
     * Repeated uses at the same instance share one question. Keeping the
     * original node also records the exact source to invalidate. */
    if (instance || atom_has_vars(source->goal)) {
        void **at = pl_entry(p, &c->instances, source, NULL);
        if (!*at)
            *at = pl_alloc(&p->scratch, sizeof(Instances));
        Instances *group = *at;
        if (!instance) {
            if (group->family.asked)
                return group->family.support;
            Question *any = new_question(p, c, source, NULL);
            CettaCondition bit = checked_condition(cetta_condition_question(&c->graph, any->number));
            return checked_condition(cetta_condition_family(&c->graph, &group->family, bit));
        }
        CettaAnswerIndex *index = &group->keys;
        uint32_t hash = variant_hash(p, instance);
        CettaAnswerSlot *slot = cetta_answer_index_find(index, instance, hash, variant, p);
        if (!slot) {
            slot = cetta_answer_index_append(&p->scratch, index, instance, hash, variant_hash, p);
            if (!slot)
                pl_exhausted();
            Question *one = new_question(p, c, source, instance);
            CettaCondition bit = checked_condition(cetta_condition_question(&c->graph, one->number));
            slot->position = checked_condition(cetta_condition_instance(&c->graph, &group->family, bit));
        }
        return (CettaCondition)slot->position;
    }
    void **at = pl_entry(p, &c->tests, source, NULL);
    if (!*at)
        *at = new_question(p, c, source, NULL);
    return checked_condition(cetta_condition_question(&c->graph, ((Question *)*at)->number));
}

static bool input_support(Pl *p, Conditions *c, Node *node, CettaCondition *out) {
    if (!node || node->truth == SUPPORT_TRUE) {
        *out = CETTA_ALWAYS;
        return true;
    }
    *out = CETTA_NEVER;
    if (node->truth == SUPPORT_FALSE)
        return true;
    for (Proof *q = node->proofs; q; q = q->next) {
        CettaCondition both = CETTA_ALWAYS;
        Atom *frame = NULL;
        for (uint32_t j = 0; j < q->count; ++j) {
            Premise x = q->body[j];
            Atom *instance = NULL;
            if (x.argument) {
                if (!frame)
                    frame = pl_open_term(p->run.scan, q->instances);
                instance = frame->expr.elems[x.argument + 1];
            }
            Table *owner = x.node->owner;
            if (owner->rank != UINT32_MAX && (!x.negative || x.node != owner->presence))
                return false;
            if (atom_has_vars(instance ? instance : x.node->goal)) {
                if (owner->rank != UINT32_MAX || owner->inputs)
                    return false;
                if (x.negative) {
                    if (x.node != owner->presence || instance)
                        return false;
                } else {
                    if (!instance || !q->separate || only_witness(p, owner) != x.node ||
                        !pl_variant(p, instance, x.node->goal))
                        return false;
                    instance = NULL;
                }
            }
            CettaCondition term = question(p, c, x.node, instance);
            both = checked_condition(cetta_condition_and(&c->graph, both,
                                              x.negative ? cetta_condition_not(term) : term));
        }
        *out = checked_condition(cetta_condition_or(&c->graph, *out, both));
    }
    return true;
}

typedef struct {
    Candidate candidate;
    CettaCondition guard;
    uint32_t position;
    size_t previous;
    bool positional;
} Outcome;
typedef struct {
    CettaAnswerIndex index;
    Outcome *items;
    size_t count, capacity;
    CettaCondition empty;
} Outcomes;

/* A projected open result retains its whole source tuple. Equal visible
 * variables can carry different delayed goals. For closed results all
 * remaining restrictions already belong to the common input key. */
static bool same_candidate(Pl *p, Candidate a, Candidate b) {
    if (!pl_variant(p, a.value, b.value))
        return false;
    return !atom_has_vars(a.value) ||
           (a.row->waits == b.row->waits && pl_variant(p, a.row->tuple, b.row->tuple));
}

/* The guards partition the possible resolutions. A split can reach
 * the same value along either branch, in which case take their union. */
static void include_outcome(Pl *p, Conditions *c, Outcomes *out,
                            Candidate candidate, uint32_t position, CettaCondition guard) {
    if (guard == CETTA_NEVER)
        return;
    Atom *value = candidate.value;
    uint32_t hash = variant_hash(p, value);
    CettaAnswerSlot *slot = cetta_answer_index_find(&out->index, value, hash, variant, p);
    size_t previous = slot ? slot->position + 1 : 0;
    for (size_t i = previous; i; i = out->items[i - 1].previous) {
        Outcome *prior = &out->items[i - 1];
        if (prior->position != position || !same_candidate(p, prior->candidate, candidate))
            continue;
        prior->guard = checked_condition(cetta_condition_or(&c->graph, prior->guard, guard));
        return;
    }
    if (out->count == out->capacity) {
        size_t cap = out->capacity ? 2 * out->capacity : 4;
        if (cap <= out->capacity || cap > SIZE_MAX / sizeof(Outcome))
            pl_exhausted();
        Outcome *items = pl_raw(&p->scratch, cap * sizeof(*items));
        if (out->capacity)
            memcpy(items, out->items, out->capacity * sizeof(*items));
        out->items = items;
        out->capacity = cap;
    }
    if (previous)
        out->items[previous - 1].positional = true;
    else
        slot = cetta_answer_index_append(&p->scratch, &out->index, value, hash, variant_hash, p);
    if (!slot)
        pl_exhausted();
    slot->position = out->count++;
    out->items[slot->position] = (Outcome){candidate, guard, position, previous, previous != 0};
}

/* The working graph also contains intermediate results and the apply
 * cache. Keep just the reachable decisions, once per output group. */
static Guards *keep_guards(Pl *p, Table *e, Conditions *c, Outcomes *out) {
    size_t length = c->graph.count;
    CettaCondition *map = pl_alloc(&p->scratch, (length + 1) * sizeof(*map));
    for (size_t j = 0; j < out->count; ++j)
        map[out->items[j].guard >> 1] = 1;
    size_t count = 0;
    for (size_t i = length; i; --i) {
        if (!map[i]) continue;
        CettaDecision d = c->graph.nodes[i - 1];
        map[d.no >> 1] = map[d.yes >> 1] = 1;
        ++count;
    }
    if (!count)
        return NULL;
    map[0] = 0;
    if (count > (SIZE_MAX - sizeof(Guards)) / sizeof(Branch))
        pl_exhausted();
    Guards *kept = pl_alloc(&e->storage->arena, sizeof(*kept) + count * sizeof(Branch));
    kept->exhaustive = out->empty == CETTA_NEVER ? out->count : 0;
    Question **names = pl_raw(&p->scratch, c->last->number * sizeof(*names));
    for (Question *q = c->last; q; q = q->previous)
        names[q->number - 1] = q;
    for (size_t i = 1; i <= length; ++i) {
        if (!map[i]) continue;
        CettaDecision d = c->graph.nodes[i - 1];
        Branch *b = &kept->steps[kept->count++];
        Question *q = names[d.question - 1];
        if (q->instance && !arena_owns_atom(&e->storage->arena, q->instance) &&
            !(q->instance = extend_storage(&e->storage->arena, q->instance)))
            pl_exhausted();
        *b = (Branch){q->node, q->instance, renamed(map, d.no), renamed(map, d.yes)};
        map[i] = (CettaCondition)kept->count << 1;
    }
    for (size_t j = 0; j < out->count; ++j)
        out->items[j].guard = renamed(map, out->items[j].guard);
    return kept;
}

/* In each resolution, omit absent candidates and fold the rest in
 * clause order. Equal current values are one table answer. Only a
 * jointly possible pair can need the user's combining operation. */
static bool fold_group(Pl *p, Table *e, CettaAnswerSlot *slot, uint32_t *published) {
    Conditions c = {.graph = {.context = p, .allocate = temporary_nodes}};
    PureJoin join = {0};
    Outcomes states[2] = {0};
    states[0].empty = CETTA_ALWAYS;
    Outcomes *from = states, *to = states + 1;
    uint32_t at = slot->position;
    Tuple *rows = e->answers.items;
    uint32_t *order = pl_raw(&p->scratch, slot->count * sizeof(*order));
    for (size_t i = slot->count; i; --i) {
        order[i - 1] = at;
        at = rows[at].next;
    }
    uint32_t position = order[0];
    for (size_t i = 0; i < slot->count; ++i) {
        /* Within an uninterrupted run of this key, no observer can
         * distinguish where the winning value was last changed. */
        if (i && order[i] != order[i - 1] + 1)
            position = order[i];
        Tuple *row = &rows[order[i]];
        CettaCondition yes;
        if (!input_support(p, &c, row->condition, &yes))
            return refuse_selection(p, e);
        if (yes == CETTA_NEVER)
            continue;
        Candidate current = {output_of(p, e->join, stored_head(p, e, row)), row};
        CettaCondition no = cetta_condition_not(yes);
        if (to->index.capacity)
            memset(to->index.slots, 0, to->index.capacity * sizeof(*to->index.slots));
        to->count = to->index.keys = to->index.positions = 0;
        to->empty = checked_condition(cetta_condition_and(&c.graph, from->empty, no));
        for (size_t j = 0; j < from->count; ++j) {
            Outcome prior = from->items[j];
            Candidate old = prior.candidate;
            if (e->join->kind == FIRST_VALUE ||
                (e->join->kind != USER_JOIN && same_candidate(p, old, current))) {
                include_outcome(p, &c, to, old, prior.position, prior.guard);
                continue;
            }
            include_outcome(p, &c, to, old, prior.position,
                            checked_condition(cetta_condition_and(&c.graph, prior.guard, no)));
            CettaCondition both = checked_condition(cetta_condition_and(&c.graph, prior.guard, yes));
            if (both == CETTA_NEVER)
                continue;
            Candidate result;
            bool open = atom_has_vars(old.value) || atom_has_vars(current.value);
            if (e->join->kind == USER_JOIN) {
                if (!join.expression && !join.add && !pure_join(p, e->join, &join))
                    return refuse_selection(p, e);
                if (!join.test && !join.arithmetic && join.slots == 3 && join.expression &&
                    (join_input(join.expression, 0) || join_input(join.expression, 1))) {
                    result = join_input(join.expression, 0) ? old : current;
                } else {
                    if (open)
                        return refuse_selection(p, e);
                    result = (Candidate){combine(p, &join, old.value, current.value), old.row};
                    if (!result.value)
                        return p->error ? false : refuse_selection(p, e);
                }
            } else {
                if (open)
                    return refuse_selection(p, e);
                int cmp = pl_compare_images(p, current.value, old.value);
                bool replace = e->join->kind == MINIMUM ? cmp < 0 : cmp > 0;
                result = replace ? current : old;
            }
            uint32_t where = same_candidate(p, result, old) ? prior.position : position;
            include_outcome(p, &c, to, result, where, both);
        }
        include_outcome(p, &c, to, current, position,
                        checked_condition(cetta_condition_and(&c.graph, from->empty, yes)));
        Outcomes *swap = from;
        from = to;
        to = swap;
    }
    if (from->empty == CETTA_NEVER)
        e->certain = true;
    Guards *guards = keep_guards(p, e, &c, from);
    for (size_t i = 0; i < slot->count; ++i)
        rows[order[i]].next = 0;
    for (size_t i = from->count; i; --i) {
        Outcome result = from->items[i - 1];
        Tuple *base = result.candidate.row;
        Atom *value = result.candidate.value;
        Arena *pool = &e->storage->arena;
        Atom *owned = base->tuple;
        if (value != output_of(p, e->join, stored_head(p, e, base))) {
            Atom *projection = pl_open_term(p->run.scan, tuple_value(base));
            Atom *capture = with_output(p, e, projection, value);
            if (base->waits)
                capture = pl_term(p, "-", capture, base->tuple->expr.elems[2]);
            if (!(owned = atom_deep_copy(pool, capture)))
                pl_exhausted();
        }
        Tuple *answer = append(pool, &e->answers, owned, NULL);
        answer->waits = base->waits;
        answer->next = published[result.position];
        published[result.position] = e->answers.count - 1;
        if (result.guard != CETTA_ALWAYS) {
            Node *node = answer->condition = support_node(e, stored_head(p, e, answer));
            node->guards = guards;
            node->root = result.guard;
            node->positional = result.positional;
        }
    }
    return true;
}

/* A key is known to have an answer as soon as any of its candidates
 * has unconditional support. A specific winner needs more information.
 * Walk the possible values in preference order until the first certain
 * one. The shared prefix of earlier winners is its negative guard. */
static bool select_group(Pl *p, Table *e, CettaAnswerSlot *slot) {
    Conditions c = {.graph = {.context = p, .allocate = temporary_nodes}};
    CettaCondition covered = CETTA_NEVER;
    Candidate *values = pl_raw(&p->scratch, slot->count * sizeof(*values));
    uint32_t at = slot->position;
    size_t n = 0;
    for (size_t i = 0; i < slot->count; ++i) {
        Tuple *row = &e->answers.items[at];
        at = row->next;
        row->next = 0; /* hidden unless selected below */
        if (row->condition && row->condition->truth == SUPPORT_FALSE) continue;
        if (row->condition && row->condition->truth == SUPPORT_TRUE)
            row->condition = NULL;
        Atom *value = output_of(p, e->join, stored_head(p, e, row));
        if (atom_has_vars(value)) return refuse_selection(p, e);
        values[n++] = (Candidate){value, row};
    }
    pl_sort_active(p, (Atom **)values, n, sizeof(*values), false, false);
    bool forward = e->join->kind == MINIMUM;
    Node *earlier = NULL;
    for (size_t i = 0; i < n;) {
        Candidate best = values[forward ? i : n-i-1];
        Tuple *row = best.row;
        /* Equal values at one priority have alternative proofs. */
        while (++i < n) {
            Candidate other = values[forward ? i : n-i-1];
            if (!pl_variant(p, best.value, other.value)) break;
            if (!other.row->condition)
                row->condition = NULL;
            else if (row->condition) {
                Proof *q = other.row->condition->proofs;
                if (q) {
                    Proof *last = q;
                    while (last->next) last = last->next;
                    last->next = row->condition->proofs;
                    row->condition->proofs = q;
                }
            }
        }
        /* Repeated questions need not give independent alternatives.
         * A price supported only where a better price wins is absent. */
        CettaCondition support;
        if (!input_support(p, &c, row->condition, &support))
            return refuse_selection(p, e);
        CettaCondition selected = checked_condition(cetta_condition_and(
            &c.graph, support, cetta_condition_not(covered)));
        if (selected == CETTA_NEVER)
            continue;
        covered = checked_condition(cetta_condition_or(&c.graph, covered, support));
        row->next = UINT32_MAX;
        if (selected == CETTA_ALWAYS)
            row->condition = NULL;
        if (covered == CETTA_ALWAYS) {
            e->certain = true;
            if (earlier && !row->condition) {
                Node *node = row->condition = support_node(e, stored_head(p, e, row));
                node->proofs = new_proof(node, 0);
            }
            if (row->condition)
                row->condition->earlier = earlier;
            break;
        }
        row->condition->earlier = earlier;
        earlier = row->condition;
    }
    return true;
}

static bool select_candidates(Pl *p, Table *e, bool recursive) {
    ArenaMark start = arena_mark(&p->scratch);
    uint32_t length = e->answers.count;
    uint32_t *published = NULL;
    for (size_t i = 0; i < e->latest->capacity; ++i) {
        CettaAnswerSlot *slot = &e->latest->slots[i];
        if (slot->count < 2) continue;
        bool fold = recursive || e->join->kind == USER_JOIN || e->join->kind == FIRST_VALUE;
        /* Only closed, contiguous values admit a sorted preference
         * prefix. Mutually exclusive open rows need no comparison. */
        for (size_t n = 0, at = slot->position; !fold && n < slot->count; ++n, --at) {
            Tuple *row = &e->answers.items[at];
            fold = (n+1 < slot->count && row->next != at-1) ||
                   atom_has_vars(output_of(p, e->join, stored_head(p, e, row)));
        }
        if (fold && !published) {
            published = pl_raw(&p->scratch, length * sizeof(*published));
            memset(published, 0xff, length * sizeof(*published));
        }
        ArenaMark mark = arena_mark(&p->scratch);
        bool ok = fold ? fold_group(p, e, slot, published) : select_group(p, e, slot);
        arena_reset(&p->scratch, mark);
        if (!ok) {
            arena_reset(&p->scratch, start);
            return false;
        }
    }
    if (published) {
        /* Hash slots determine equality only. Publish the unchanged
         * rows and the surviving alternatives in occurrence order. */
        Tuple *rows = e->answers.items;
        Tuple *ordered = pl_raw(&p->scratch, e->answers.count * sizeof(*rows));
        uint32_t count = 0;
        for (uint32_t i = 0; i < length; ++i) {
            if (rows[i].next == UINT32_MAX)
                ordered[count++] = rows[i];
            for (uint32_t k = published[i]; k != UINT32_MAX; k = rows[k].next) {
                ordered[count] = rows[k];
                ordered[count++].next = UINT32_MAX;
            }
        }
        memcpy(rows, ordered, count * sizeof(*rows));
        e->answers.count = count;
    }
    arena_reset(&p->scratch, start);
    return true;
}

/* A supersession belongs to the revision that produced it. It cannot
 * hide the answer from a consumer already reading an earlier prefix. */
static uint32_t next_visible(Table *e, uint32_t i, uint32_t end) {
    if (e->latest)
        while (i < end && e->answers.items[i].next < end) ++i;
    return i;
}

/* The live index still addresses the unfiltered answer array here. Mark
 * survivors before truth resolution compacts it and completion releases
 * the index. This needs no second copy of either table. */
static void mark_previous_answers(Pl *p, Table *e) {
    const Table *old = e->previous;
    if (!old || e->join || !e->predicate->watched ||
        !(e->predicate->kept & PL_MONOTONIC) || e->abandoned || e->retire)
        return;
    e->updated_from = old->id + 1;
    for (uint32_t i = 0; i < old->answers.count; ++i) {
        const Tuple *prior = &old->answers.items[i];
        if (prior->condition)
            continue;
        uint32_t first;
        uint32_t hash = e->answers.general_keys
            ? term_graph_variant_hash(prior->tuple, p->lists, atom_hash)
            : atom_hash(prior->tuple);
        Tuple *row = find_variant(p, &e->answers, NULL, prior->tuple,
                                  prior->waits, hash, &first);
        if (row)
            row->seen_before = true;
    }
}

static void settle(Table *e) {
    release_fold(e);
    cetta_gslt_u32_index_free_v1(&e->answers.index);
    if (!e->latest) return;
    uint32_t n = 0;
    for (uint32_t i = 0; i < e->answers.count; ++i)
        if (e->answers.items[i].next == UINT32_MAX)
            e->answers.items[n++] = e->answers.items[i];
    e->answers.count = n;
    e->latest = NULL;
}

/* Preserve the dependency of an older reader only when its whole
 * observation remains the same. A residual program or an attached
 * restriction can change independently of its displayed result. */
static bool same_results(Pl *p, const Table *current, const Table *old) {
    if (current->abandoned || current->inputs || old->inputs ||
        old->answers.count != current->answers.count)
        return false;
    for (uint32_t i = 0; i < old->answers.count; ++i) {
        const Tuple *a = &old->answers.items[i], *b = &current->answers.items[i];
        if (a->waits || b->waits || a->condition || b->condition ||
            !pl_variant(p, a->tuple, b->tuple))
            return false;
    }
    return true;
}

/* On an ordinary update it suffices to recognise staleness when a
 * variant is next used. Refreshing a child to an equal answer can
 * close that interval before its parent is queried. Sample the old
 * readers on both sides of that change, once per component. */
static void check_readers(Pl *p, Tables *s, bool closing) {
    for (uint32_t i = 0; i < s->calls.count; ++i) {
        Table *reader = s->calls.items[i].table;
        if (!reader->writer && !reader->abandoned && reader->reads && (!closing || reader->stale))
            (void)validated(p, reader);
    }
}

/* The old observation remains published until the new component has
 * finished successfully. Only the active suffix could have read the
 * replacement already. Redirect those edges to the stable observation,
 * including edges inside the component, before releasing the schedule. */
static void renew_reads(Tables *s, Table *e) {
    CettaProducerFootprint *old = e->previous->reads, *fresh = e->reads;
    if (!old || old == fresh)
        return;
    old->first = fresh ? fresh->first : NULL;
    old->checked = 0;
    e->reads = old;
    ((CallReads *)old)->owner = e;
    if (fresh)
        for (uint32_t i = s->run->first; i < s->calls.count; ++i) {
            CettaProducerFootprint *reader = s->calls.items[i].table->reads;
            if (reader)
                for (CettaProducerObservation *r = reader->first; r; r = r->next)
                    if (!r->revision && r->producer == fresh)
                        r->producer = old;
        }
}

/* What linear_producer says of the clauses holds as long as they stay the same. Other
 * predicates can change meanwhile, for instance by another thread. Nor does it matter whether
 * goals wait for variables elsewhere: none of them is in the call, and equations make none. */
static bool same_clauses(const Table *e) {
    return e->predicate->revision <= e->interpretation;
}
/* Only within this reader is the continuation known to have no write.
 * The outer call still receives fresh assignable values. */
static const CettaAnswerStorage *read_loan(const Pl *p, const Table *e) {
    return e->linear && p->run.producer && p->run.producer->current == e &&
           same_clauses(e) ? e->storage : NULL;
}

/* A consumer reads one prefix, even if its continuation extends the
 * table. Each proof imports its own variables. A pending retry retains
 * the prefix even across abolish_all_tables/0. */
static bool replay(Pl *p, Goal *g, Table *e, uint32_t i, uint32_t end) {
    i = next_visible(e, i, end);
    if (i == end)
        return false;
    uint32_t more = next_visible(e, i + 1, end);
    if (g->op != TABLE_NEXT &&
        !cetta_answer_storage_retain_into(p->tables->storage, &p->run.scan->terms))
        pl_exhausted();
    if (more < end) {
        Goal *next = pl_goal(p, TABLE_NEXT, g->next, g->handler, g->cut);
        next->table.call = g->table.call;
        next->table.source = e;
        next->table.position = more;
        next->table.end = end;
        pl_choice(p, next);
    }
    Tuple *stored = &e->answers.items[i];
    Atom *row = tuple_value(stored);
    const CettaAnswerStorage *loan = read_loan(p, e);
    Atom *call = g->table.call;
    if (e->inputs && stored->waits) {
        Atom *waits, *answer = pl_without_waiting(p, pl_fresh_pair(p, stored->tuple), &waits);
        if (!meet(p, call, answer))
            return false;
        pl_wake(p);
        pl_merge_waiting(p, call->expr.elems[2], waits);
    } else {
        Atom *answer = stored->waits ? recalled(p, stored) :
                       loan ? pl_read_image(p, row, loan) : pl_table_instance(p, call, row);
        if (!answer || !meet(p, call, answer))
            return false;
    }
    /* A literal cut may be reached through a later conjunction. Track
     * the successful read on the innermost saved choice. A retry erases
     * that dependency, as well as the bindings established by the read. */
    if (e->rank != UINT32_MAX && p->run.producer && p->run.depth) {
        Goal *saved = p->run.choices[p->run.depth - 1].resume;
        if (saved && saved->op == RESTORE_ATOMS) {
            saved->incomplete = true;
            if (p->run.producer->current->fold)
                saved->fold_path = read_path(p, p->run.producer, e, i);
        }
    }
    Node *node = stored->condition;
    if (p->run.producer && e->join && g->next && g->next->op == TABLE_SAVE && !node)
        p->run.producer->forwarded = true;
    return !node || require(p, node, atom_has_vars(node->goal) ? visible_call(e, call) : NULL, false);
}

void pl_retain_table(Table *e, Arena *pool) {
    if (!cetta_answer_storage_retain_into(e->storage, pool))
        pl_exhausted();
}

/* One occurrence, preceded and followed only by equations. Replaying a
 * previously consumed answer can then produce only answers already in
 * the table. Two occurrences need distinct cursors. A test of absence,
 * an effect, a cut or a join needs a different argument altogether.
 * See ProducerReadReuse.Ordered.rounds_exact. */
static bool single_read(const Pred *pred) {
    bool read = false;
    for (const Link *l = pred->all.first; l; l = l->next) {
        const Clause *c = l->clause;
        if (c->died != UINT64_MAX)
            continue;
        if (c->neck != PL_UNIFIES)
            return false;
        for (const Code *body = c->code; body;) {
            const Code *step = body->op == BOTH ? body->left : body;
            body = body->op == BOTH ? body->right : NULL;
            if (step->op == SUCCEED || step->op == UNIFY)
                continue;
            if (read || step->op != CALL || !pl_names_procedure(step) ||
                step->declaration != pred || step->supply.called)
                return false;
            read = true;
        }
    }
    return read;
}

static bool linear_producer(Pred *pred) {
    if (pred->dynamic || pred->join || pred->matches || pred->wrapping ||
        pred->meta_arguments || (pred->marks & PL_DET))
        return false;
    if (!pred->reads_classified) {
        pred->single_read = single_read(pred);
        pred->reads_classified = true;
    }
    return pred->single_read;
}

static uint32_t unread(Pl *p, Table *e) {
    if (!e->linear || !same_clauses(e)) {
        e->runs_again |= e->linear;
        e->linear = false;
        return 0;
    }
    uint32_t start = e->consumed;
    e->consumed = e->answers.count;
    return start;
}

/* A reader in the same component sees a growing prefix. A positive
 * continuation can be retried on its extension. Committing to the
 * failure of the prefix (including the Else of a soft cut), collecting
 * it as a complete list, or certifying determinism cannot be undone by
 * adding another proof. Inspect just the active consumer. A guard on a
 * completed child, or one entered later, has its own continuation. */
static const char *prefix_observer(const Goal *next) {
    for (const Goal *k = next; k; k = k->next) {
        switch (k->op) {
        case TABLE_SAVE:
        case TABLE_JOIN:
            return NULL;
        case COMMIT:
            if (!k->otherwise)
                break;
            return "cut";
        case PRUNE_ELSE:
        case REJECT:
        case ARM_CLEANUP:
        case SCOPE_SUCCEED:
            return "cut";
        case SAVE_SOLUTION:
            return "collect";
        case DETERMINED:
            return "determinism";
        default:
            break;
        }
    }
    return NULL;
}

/* An opaque call or a subsequently entered condition can prune its own
 * choices. Only a cut crossing the read can discard pending evidence. */
bool pl_table_cut(Pl *p, size_t depth) {
    for (size_t i = p->run.depth; i > depth; --i) {
        const Goal *saved = p->run.choices[i - 1].resume;
        if (saved && saved->op == RESTORE_ATOMS && saved->incomplete)
            return pl_atom_permission(p, "cut", "incomplete_table",
                                      pl_owner_atom(p, p->run.producer->current->predicate));
    }
    return true;
}

/* A cut in the rest of a clause behind a read that goes on. */
bool pl_cut_unfinished(Pl *p, const PlCall *call) {
    (void)call;
    const Producer *f = p->run.producer;
    return pl_atom_permission(p, "cut", "incomplete_table",
                              f ? pl_owner_atom(p, f->current->predicate) : pl_symbol_atom(p, "!"));
}

/* A suspended read resumes as syntax. Inspect that same continuation
 * on both entrances, including both sides of a conjunction. Only the
 * original protected operations can act on the alternatives. */
static Atom *observer_tail(Pl *p, Goal *read, Atom **output) {
    PlRest rest;
    if (!pl_table_continuation(p, read->table.call, read->next, &rest))
        return NULL;
    Atom *tail = rest.goal;
    *output = rest.output;
    ArenaMark mark = arena_mark(&p->scratch);
    PlMap visited = {0};
    Atom **later = NULL;
    size_t n = 0, cap = 0;
    Atom *part = tail;
    for (;;) {
        part = pl_scan_resolve(p, part);
        unsigned arity = 0;
        Name name = pl_called(p, part, &arity);
        Op op = name ? pl_name_opcode(p, name, arity) : META;
        if (op == BOTH) {
            /* Shared subgoals need their permission checked once.
             * Execution still visits each occurrence. */
            if (pl_first_visit(p, &visited, part, NULL)) {
                PUSH_TEMP(later, n, cap, part->expr.elems[2]);
                part = part->expr.elems[1];
                continue;
            }
        } else if (op != SUCCEED && op != FAIL &&
                   !(name && pl_protected(p, name, arity) &&
                     (op == ARITHMETIC || pl_binary_term_op(op) ||
                      (arity == 1 && pl_type_test_mask(name))))) {
            tail = NULL;
            break;
        }
        if (!n)
            break;
        part = later[--n];
    }
    pl_drop(later);
    arena_reset(&p->scratch, mark);
    return tail;
}

/* For each key in each resolution, reading its current selected value
 * straight back as an input leaves both value and position unchanged.
 * The variables in the call must be the variables of the projection.
 * A variant may instead transfer a value to a different key. */
static bool direct_feedback(Pl *p, Table *e, Goal *g) {
    if (!g->next || g->next->op != TABLE_SAVE || e->inputs || waits_within(p, g->table.call) ||
        !pl_identical(p, g->table.call, g->next->capture))
        return false;
    Feedback domain = CLOSED_FEEDBACK;
    if (e->join->kind == USER_JOIN) {
        PureJoin join;
        if (!pure_join(p, e->join, &join) || join.add)
            return false;
        Term *t = join.expression;
        if (join.test)
            domain = join.domain;
        else if (join.slots > 3)
            return false;
        else if (join.arithmetic) {
            if (!has(t, "min", 2) && !has(t, "max", 2) && pl_tag(t) != VARIABLE)
                return false;
            if (pl_tag(t) != VARIABLE &&
                (pl_tag(raw_arg(t, 0)) != VARIABLE || pl_tag(raw_arg(t, 1)) != VARIABLE))
                return false;
            domain = INTEGER_FEEDBACK;
        } else if (pl_tag(t) != VARIABLE)
            return false;
    }
    if (e->feedback == domain)
        return true;
    for (uint32_t i = 0; i < e->answers.count; ++i) {
        Tuple *row = &e->answers.items[i];
        if (row->waits || !feedback_domain(p, domain, stored_head(p, e, row), e->join))
            return false;
    }
    e->feedback = domain;
    return true;
}

/* The rest of the clause goes on by itself with each further answer. A better value is one, too.
 * The goals before the read have run once and for all, so the state that they have left belongs
 * to it: what waits for its variables, and the conditions that were met. The present branch goes
 * on with the answers known so far. But if a catcher or a limit is around the read, those come
 * later, too, and the result is false: the end of the scope for one answer does not concern the
 * others, whatever the order in which they are found. */
static bool note_reading(Pl *p, Producer *reader, Table *e, Goal *g, bool direct) {
    Table *target = reader->current;
    if (target->runs_again || (target == e && target->linear))
        return true;
    PlRest rest;
    if ((e->join && e->runs_again) || !pl_table_continuation(p, g->table.call, g->next, &rest)) {
        target->runs_again = true;
        return true;
    }
    const PlCondition *met = p->run.conditions + reader->condition_base;
    size_t n = p->run.conditioned - reader->condition_base;
    if (n > UINT32_MAX - 4)
        pl_exhausted();
    Atom **parts = pl_raw(&p->scratch, (n + 3) * sizeof(*parts));
    parts[0] = rest.output;
    parts[1] = g->table.call;
    parts[2] = rest.goal;
    for (size_t i = 0; i < n; ++i)
        parts[i + 3] = met[i].instance ? met[i].instance : pl_symbol_atom(p, "true");
    Atom *state = pl_term_of(p, "$delivery", parts, (unsigned)(n + 3));
    Atom *waits = pl_waits_of_branch(p, state);
    state = pl_replace_parts(p, &rest, waits ? pl_term(p, "-", state, waits) : state);
    state = branch_apart(p, &rest, state, waits);
    Arena *pool = &target->storage->arena;
    Reading *r = pl_alloc(pool, sizeof(*r));
    *r = (Reading){.source = e, .target = target, .seen = e->answers.count, .also = e->readings,
                   .state = atom_deep_copy(pool, pl_ordered_image(p, state)),
                   .waits = waits != NULL, .conditions = (uint32_t)n,
                   .direct = direct, .waiting = direct,
                   .met = n ? pl_raw(pool, n * sizeof(*r->met)) : NULL};
    if (!r->state)
        pl_exhausted();
    for (size_t i = 0; i < n; ++i)
        r->met[i] = (Met){met[i].node, met[i].instance != NULL, met[i].negative,
                          met[i].node ? 0 : (uint32_t)(met[i].start - reader->condition_base)};
    e->readings = r;
    if (!rest.scoped)
        return true;
    r->seen = 0;
    if (e->answers.count) {
        has_arrived(r);
        schedule(p->tables, target->rank);
    }
    return false;
}
/* Its own branch opens what the read has kept. */
static bool resume_reading(Pl *p, Goal *g) {
    const Reading *r = g->table.reading;
    Atom *state = branch_again(p, r->state), *waits;
    if (r->waits) {
        state = pl_without_waiting(p, state, &waits);
        pl_wait_again(p, waits, false);
        state = pl_open_term(p->run.scan, state);
    }
    for (uint32_t i = 0; i < r->conditions; ++i)
        if (r->met[i].node)
            (void)require(p, r->met[i].node, r->met[i].given ? pl_part(p, state, i + 3) : NULL,
                          r->met[i].negative);
        else
            end_group(p, p->run.producer->condition_base + r->met[i].start);
    Goal *own = pl_goal(p, TABLE_SAVE, NULL, g->handler, g->cut);
    own->capture = pl_part(p, state, 0);
    Goal *read = pl_goal(p, TABLE_NEXT, pl_syntax_goal(p, pl_part(p, state, 2), own, g->cut),
                         g->handler, g->cut);
    read->table.call = pl_part(p, state, 1);
    read->table.source = r->source;
    read->table.position = g->table.position;
    read->table.end = g->table.end;
    pl_retain_table(r->source, &p->run.scan->terms);
    p->run.todo = read;
    return true;
}
/* What has come for the reads of E since they last had something. */
static bool deliver(Pl *p, Table *e, Goal *save) {
    Goal **arms = NULL;
    size_t n = 0, room = 0;
    Reading *r = e->arrivals;
    e->arrivals = e->last_arrival = NULL;
    for (; r; r = r->later) {
        uint32_t end = r->source->answers.count, from = r->source->whole && r->seen < end ? 0 : r->seen;
        r->waiting = false;
        r->seen = end;
        if (from == end)
            continue;
        Goal *arm = pl_goal(p, TABLE_RESUME, NULL, save->handler, save->cut);
        arm->table.source = r->source;
        arm->table.reading = r;
        arm->table.position = from;
        arm->table.end = end;
        pl_retain_table(r->source, &p->run.scan->terms);
        PUSH_TEMP(arms, n, room, arm);
    }
    p->run.todo = n ? arms[0] : pl_goal(p, FAIL, save, save->handler, p->run.depth);
    while (n > 1)
        pl_choice(p, arms[--n]);
    pl_drop(arms);
    return true;
}

static bool consume(Pl *p, Goal *g, Table *e) {
    Producer *reader = p->run.producer;
    Tables *s = p->tables;
    if (e->rank == UINT32_MAX)
        ++e->counts.calls;
    if (g->table.refresh)
        return true;
    if (reader)
        subscribe_result(p, reader, e, g);
    if (reader && e->rank != UINT32_MAX) {
        const char *observer = prefix_observer(g->next);
        if (observer)
            return pl_atom_permission(p, observer, "incomplete_table",
                                      pl_owner_atom(p, e->predicate));
        cetta_producer_reach(&s->run->open, reader->requested->rank, e->rank);
    }
    if (g->negative)
        return negative_call(p, e);
    if (reader && reader->current == e && e->join && direct_feedback(p, e, g)) {
        note_reading(p, reader, e, g, true);
        return false;
    }
    if (reader && e->rank != UINT32_MAX)
        reader->current->growing_inputs = true;
    if (reader && e->join && e->rank != UINT32_MAX) {
        /* When entry is through the aggregate, a negative dependency
         * can reach us before the last contribution. Wait for the end
         * of its round, including when that round added no new rows. */
        if (!e->round_closed && reader->negative && !e->growing_inputs) {
            Atom *output, *tail;
            if (reader->current->fold || reader->current->inputs ||
                p->run.conditioned != reader->condition_base ||
                !(tail = observer_tail(p, g, &output)))
                return refuse_selection(p, e);
            Atom *state = pl_term(p, "$delivery", output, g->table.call, tail);
            if (waits_within(p, state))
                return refuse_selection(p, e);
            Arena *pool = &e->storage->arena;
            Observer *observer = pl_alloc(pool, sizeof(*observer));
            observer->target = reader->current;
            observer->state = atom_deep_copy(pool, pl_ordered_image(p, state));
            if (!observer->state)
                pl_exhausted();
            if (e->last)
                e->last->next = observer;
            else
                e->waiting = observer;
            e->last = observer;
            return false;
        }
        /* If all its open inputs are negative, the set of contributions
         * is now fixed. Keep their tests as equations in this component.
         * A positive recursive read can still grow the set itself. */
        Atom *output, *tail;
        if ((e->contested || e->guarded_values) &&
            (!(tail = observer_tail(p, g, &output)) ||
             waits_within(p, pl_term(p, "$delivery", output, g->table.call, tail))))
            return refuse_selection(p, e);
        if (e->contested) {
            if (!e->round_closed || e->growing_inputs || e->read_values)
                return refuse_selection(p, e);
            if (!select_candidates(p, e, true))
                return false;
            settle(e);
            e->contested = false;
            e->guarded_values = true;
        }
        e->read_values = true;
    }
    if (reader && e->rank != UINT32_MAX &&
        !cetta_producer_dependencies_link(&s->run->dependencies, reader->current->rank, e->rank))
        pl_exhausted();
    if (reader && e->rank != UINT32_MAX && !note_reading(p, reader, e, g, false))
        return false;
    uint32_t start = reader && reader->current == e ? unread(p, e) : 0;
    return replay(p, g, e, start, e->answers.count);
}

/* A length alone is not a cursor. An unrelated table, even a longer
 * variant of this call after a retraction, cannot serve the suffix. */
static Table *continued_table(Pl *p, const Transfer *t) {
    const CallReads *read = t->child;
    uint32_t first;
    uint32_t hash = term_graph_variant_hash(read->goal, p->lists, atom_hash);
    Tuple *row = find_variant(p, &p->tables->calls, read->predicate, read->goal, false,
                              hash, &first);
    Table *child = row ? row->table : NULL;
    return child && child->rank == UINT32_MAX && child->series == t->series &&
           child->answers.count >= t->since && validated(p, child) ? child : NULL;
}

static Atom *arrival(Pl *p, const Transfer *t, Goal *save, Atom *fact, Atom *fact_waits,
                     Atom *body, Atom *choices) {
    Atom *state = branch_again(p, t->pair);
    Atom *match = pl_term(p, "=", pl_part(p, state, 1), fact);
    Atom *head = pl_term(p, "=", save->capture, pl_part(p, state, 0));
    Atom *tail = pl_part(p, state, 2);
    if (body)
        tail = pl_term(p, ",", body, tail);
    Atom *arm = pl_term(p, ",", match, pl_term(p, ",", head, tail));
    Atom *waits[] = {fact_waits, state->expr.len == 5 ? pl_part(p, state, 3) : NULL};
    for (size_t i = 0; i < 2; ++i)
        if (waits[i])
            arm = pl_term(p, ",", pl_term(p, "$wait_again", waits[i]), arm);
    return choices ? pl_term(p, ";", arm, choices) : arm;
}

/* The old rows and captured terms are immutable in this same storage.
 * Register the *current* revision even for a pattern that accepts none
 * of the additions. Preserve both the order of the subscriptions and
 * insertion order within each one. */
static bool resume_transfers(Pl *p, Table *e, Goal *save) {
    Table *old = e->previous;
    if (!old || !old->transfers || old->restart_body || e->fold || e->inputs ||
        e->answers.count || e->transfers || waits_within(p, save->capture))
        return false;
    bool restart;
    table_inputs(p, old, NULL, &restart);
    if (restart)
        return false;
    for (uint32_t i = 0; i < old->answers.count; ++i)
        if (old->answers.items[i].condition || (old->answers.items[i].waits && e->join))
            return false;

    Scan *scan = p->run.scan;
    Atom *choices = NULL;
    if (forwarding(old->transfers)) {
        if (old->separate_answer)
            return false;
        for (const Transfer *t = old->transfers; t; t = t->next) {
            Atom *pair = pl_open_term(scan, pl_own_image(p, t->pair));
            Atom *head = pl_term(p, "=", save->capture, pl_part(p, pair, 0));
            Atom *arm = pl_term(p, ",", head, pl_part(p, pair, 1));
            choices = choices ? pl_term(p, ";", arm, choices) : arm;
        }
        p->run.todo = pl_syntax_goal(p, choices, save, p->run.depth);
        return true;
    }
    Transfer *resumed = NULL, **slot = &resumed;
    for (const Transfer *t = old->transfers; t; t = t->next) {
        Watch *w = t->source;
        Transfer next = *t;
        if (w) {
            for (const Addition *d = w->added; d && d->after > t->since; d = d->earlier) {
                Clause *c = pl_live(p, d->birth);
                if (!c || c->neck != PL_UNIFIES || !pl_accessible(c, p->owned.scope))
                    return false;
                Atom *body, *fact = pl_added_instance(p, c, &body);
                choices = arrival(p, t, save, fact, NULL, body, choices);
            }
            next.since = w->revision;
        } else {
            Table *child = continued_table(p, t);
            if (!child)
                return false;
            for (uint32_t i = child->answers.count; i > t->since; --i) {
                Tuple *row = &child->answers.items[i-1];
                if (row->condition)
                    return false;
                Atom *fact, *waits = NULL;
                if (row->waits)
                    fact = pl_without_waiting(p, pl_fresh_pair(p, row->tuple), &waits);
                else
                    fact = pl_own_image(p, row->tuple);
                choices = arrival(p, t, save, fact, waits, NULL, choices);
            }
            next.since = child->answers.count;
            next.child = (CallReads *)child->reads;
        }
        *slot = pl_raw(&e->storage->arena, sizeof(**slot));
        **slot = next;
        slot = &(*slot)->next;
    }
    *slot = NULL;
    e->transfers = resumed;
    for (Transfer *t = resumed; t; t = t->next) {
        Watch *w = t->source;
        if (w)
            record_read(p->tables, e, w, (CettaProducerObservation){
                .revision = &w->revision, .observed = w->revision});
        else
            record_read(p->tables, e, t->child->owner, (CettaProducerObservation){
                .producer = &t->child->reads});
    }
    for (uint32_t i = 0; i < old->answers.count; ++i) {
        const Tuple *row = &old->answers.items[i];
        bool fresh;
        if (row->waits) {
            if (!insert(p, p->tables, &e->answers, NULL, pl_fresh_pair(p, row->tuple), true, false,
                        &fresh))
                pl_exhausted();
            continue;
        }
        Goal seed = {.op = TABLE_SAVE, .capture = pl_own_image(p, row->tuple)};
        save_answer(p, p->tables, e, &seed);
    }
    if (!e->join)
        e->series = old->series;
    p->run.todo = choices ? pl_syntax_goal(p, choices, save, p->run.depth)
                          : pl_goal(p, FAIL, save, save->handler, p->run.depth);
    return true;
}

/* A new variant runs on the ordinary ordered clause continuation.
 * Recursive reads of unfinished producers use their existing answers.
 * Only a new answer schedules another pass of a dependent producer. */
static bool generate(Pl *p, Goal *done, Table *e) {
    Tables *s = p->tables;
    if (e->join && e->join->kind == USER_JOIN) {
        if (!e->fold)
            e->fold = pl_alloc(&e->storage->arena, sizeof(*e->fold));
        if (e->fold->round == SIZE_MAX)
            pl_exhausted();
        ++e->fold->round;
    }
    bool goes_on = e->started && !e->runs_again && !e->linear;
    e->started = true;
    if (!goes_on)
        cetta_producer_dependencies_clear_reads(&s->run->dependencies, e->rank);
    e->round_closed = false;
    p->run.producer->current = e;
    p->run.producer->condition_base = p->run.conditioned;
    p->run.producer->forwarded = false;
    /* A table over a dynamic predicate reads its own clauses directly,
     * even if none match. Entering those clauses bypasses normal dispatch. */
    pl_choice(p, done);
    Atom *key = s->calls.items[e->slot].tuple;
    /* A call with a cyclic argument is kept as one sealed graph. */
    Scan *scan = p->run.scan;
    const CettaAnswerStorage *loan = read_loan(p, e);
    if (loan)
        pl_retain_table(e, &scan->terms);
    Atom *supplied = e->worker.term ? pl_restore_term(p, &e->worker) : NULL;
    Atom *projection = supplied ? pl_part(p, supplied, 0)
                               : e->inputs ? pl_fresh_pair(p, key) : pl_read_image(p, key, loan);
    Atom *call = pl_value(p, visible_call(e, projection));
    if (e->inputs && !supplied)
        pl_wait_again(p, projection->expr.elems[2], false);
    if (e->predicate->dynamic && e->predicate->source_modes)
        pl_table_reads(p, e->predicate, call, NULL);
    Goal *save = pl_goal(p, TABLE_SAVE, NULL, done->handler, p->run.depth);
    save->capture = e->inputs ? projection : call;
    if (goes_on)
        return deliver(p, e, save);
    if (supplied)
        p->run.todo = pl_call_atom(p, pl_part(p, supplied, 1), save, done->handler, p->run.depth);
    else if (!resume_transfers(p, e, save))
        p->run.todo = pl_invoke_clauses(p, e->predicate, call, save);
    return p->run.todo != NULL;
}

/* A stale child may still give exactly the same observation. Before
 * re-entering the parent, refresh the children which would justify
 * that observation. Do not execute a parent effect just to discover
 * that a child's new input did not change its output. Direct changes
 * and cycles go through the ordinary component computation. */
static bool refresh_below(Pl *p, Goal *g, Table *e) {
    if (p->run.producer || g->table.checked_below || e->inputs || waits_within(p, g->table.call))
        return false;
    for (const CettaProducerObservation *r = e->reads->first; r; r = r->next)
        if (r->revision && *r->revision != r->observed)
            return false;
    Goal *later = NULL;
    for (const CettaProducerObservation *r = e->reads->first; r; r = r->next) {
        if (r->revision || cetta_producer_footprint_current(r->producer, p->generation))
            continue;
        CallReads *child = (CallReads *)r->producer;
        if (!child->owner || child->owner->abandoned || child->owner->inputs ||
            child->owner == e || !child->predicate->tabled)
            return false;
        for (const Goal *k = g; k && k->op == TABLE_ENTER && k->table.refresh; k = k->next)
            if (k->next && k->next->op == TABLE_ENTER &&
                k->next->table.predicate == child->predicate &&
                pl_variant(p, child->goal, pl_ordered_image(p, k->next->table.call)))
                return false;
        if (!later) {
            later = pl_raw(p->heap, sizeof(*later));
            *later = *g;
            later->table.checked_below = true;
        }
        Goal *read = pl_goal(p, TABLE_ENTER, later, g->handler, g->cut);
        read->table.predicate = child->predicate;
        read->table.call = pl_own_image(p, child->goal);
        read->table.refresh = true;
        read->table.checked_below = false;
        later = read;
    }
    if (!later)
        return false;
    p->run.todo = later;
    return true;
}

static Atom *module_goal(Pl *p, const Pred *pred, Atom *goal) {
    return pl_term(p, ":", pl_module_atom(p, pred->module), goal);
}

/* Exact variants have priority. On a miss use a most specific
 * covering call, keeping the earlier one for incomparable keys. Each
 * pattern is fresh because its stored variable names belong to the
 * call that created the table, not to this caller. */
static Table *subsuming_call(Pl *p, Tables *s, Pred *pred, Atom *call) {
    uint32_t first;
    Atom *goal = pl_ordered_image(p, call);
    uint32_t hash = term_graph_variant_hash(goal, p->lists, atom_hash);
    if (find_variant(p, &s->calls, pred, goal, false, hash, &first))
        return NULL;
    Table *found = NULL;
    Atom *best = NULL;
    for (uint32_t i = 0; i < s->calls.count; ++i) {
        Tuple *row = &s->calls.items[i];
        Table *candidate = row->table;
        if (candidate->abandoned || candidate->inputs || candidate->predicate != pred ||
            !accessible(p, candidate) ||
            !atom_has_vars(row->tuple) ||
            (candidate->rank == UINT32_MAX && !validated(p, candidate)))
            continue;
        Atom *pattern = pl_fresh_image(p, row->tuple);
        if (pl_subsumes(p, pattern, goal) && (!best || pl_subsumes(p, best, pattern))) {
            best = pattern;
            found = candidate;
        }
    }
    return found;
}

/* A fresh edge to an open ancestor joins the interval above its
 * component root. A chain of independent subgoals has no such edge.
 * The ordinary producer stack supplies both boundaries. */
static bool component_limit(Pl *p, Tables *s, Goal *g, Table *e) {
    Producer *reader = p->run.producer;
    if (!reader || e->rank == UINT32_MAX || e->rank > reader->requested->rank)
        return false;
    uint64_t bound = pl_table_limit(p, "max_scc_subgoals");
    if (bound < 2)
        return false;
    size_t first = e->rank, earlier;
    while ((earlier = cetta_producer_component_lowlink(&s->run->open, first)) < first)
        first = earlier;
    if (s->run->open.length - first < bound)
        return false;
    Table *root = s->calls.items[s->run->open.items[first].entry].table;
    if (root->reported_scc == bound)
        return false;
    root->reported_scc = bound;
    Atom *test = table_tripwire(p, "max_scc_subgoals", pl_table_atom(p, root->id),
                                pl_flag_atom(p, "max_scc_subgoals_action"));
    Goal *read = pl_raw(p->heap, sizeof(*read));
    *read = *g;
    read->asked = true;
    read->table.source = e;
    p->run.todo = pl_call_atom(p, test, read, g->handler, p->run.depth);
    return true;
}

static bool restrain_call(Pl *p, Goal *g, Pred *pred, uint64_t bound) {
    Name action = pl_flag_atom(p, "max_table_subgoal_size_action");
    /* A negative read asks whether any answer matches the original
     * arguments. Negating the larger variant would lose that filter. */
    if (g->negative && action && !strcmp(action, "abstract")) {
        Atom *original = module_goal(p, pred, g->table.call);
        Atom *some = pl_term(p, "tabled_call", original);
        Atom *target = pl_term(p, ":", pl_symbol_atom(p, "system"), some);
        p->run.todo = pl_call_atom(p, pl_term(p, "tnot", target), g->next, g->handler, g->cut);
        return p->run.todo != NULL;
    }
    Atom *selected = pl_new_variable(p, &p->run.scan->terms, &(PlMade){0});
    Goal *read = pl_raw(p->heap, sizeof(*read));
    *read = *g;
    read->fixed = true;
    read->table.call = selected;
    read->next = pl_equation(p, selected, g->table.call, g->next);
    Atom *test = pl_term(p, "$table_question", pl_integer_atom(p, (int64_t)(bound - 1)),
                         pl_symbol_atom(p, action ? action : "error"),
                         pl_module_atom(p, pred->module), g->table.call, selected);
    test = pl_term(p, ":", pl_symbol_atom(p, "system"), test);
    p->run.todo = pl_call_atom(p, test, read, g->handler, p->run.depth);
    return p->run.todo != NULL;
}

/* The subscription names the producer's publication, not a cursor
 * into an unfinished answer set. The call repeats lookup on every
 * wake, including cancellation or a failed publication. */
static bool wait_for_table(Pl *p, Goal *g, Table *e) {
    Producer *root = p->run.producer;
    if (root) {
        while (root->parent)
            root = root->parent;
        Table *mine = root->requested;
        for (Table *other = e->writer; other; other = other->blocked ? other->blocked->writer : NULL) {
            if (other != mine)
                continue;
            /* Closing a wait cycle gives the other execution the
             * chance to build the whole component. Release our
             * unfinished calls through their ordinary finalizers. */
            root->restart_after = e;
            ++e->counts.deadlocks;
            p->run.todo = pl_goal(p, REJECT, NULL, g->handler, root->depth);
            return true;
        }
        mine->blocked = e;
    }
    p->run.todo = g;
    pl_await_notice(p, &e->readers, INFINITY);
    if (!p->run.wake_at)
        return pl_atom_permission(p, "wait", "shared_table", pl_owner_atom(p, e->predicate));
    ++e->counts.waits;
    return true;
}

static void release_writer(Tables *s, Table *e) {
    e->writer = e->blocked = NULL;
    --s->building;
    pl_work_notify(&e->readers);
}

bool pl_table_call(Pl *p, Goal *g, Pred *pred) {
    if (p->run.producer)
        p->run.producer->requested->writer->blocked = NULL;
    if (g->asked)
        return consume(p, g, g->table.source);
    if (g->fixed)
        g->table.call = pl_value(p, g->table.call);
    for (unsigned i = 0; pred->join && i < pred->join->count; ++i) {
        unsigned column = pred->join->modes ? pred->join->columns[i] : pred->join->column;
        Atom *value = (Atom *)pl_scan_resolve(p, g->table.call->expr.elems[column]);
        if (value->kind != ATOM_VAR)
            return pl_uninstantiation(p, pl_observe_term(p, NULL, pl_ordered_image(p, value)));
    }
    if (!g->fixed && !g->table.refresh && (pred->limits || p->table_limits_set) &&
        !restraint_premise(p, pred)) {
        uint64_t bound = pred->limits ? pred->limits->subgoal : 0;
        if (!bound)
            bound = pl_table_limit(p, "max_table_subgoal_size");
        if (bound && pl_oversized(p, g->table.call, bound - 1))
            return restrain_call(p, g, pred, bound);
    }
    Tables *s = tables(p);
    /* Reserve the unwind record before making a new producer visible. */
    Producer *f = pl_raw(p->heap, sizeof(*f));
    bool fresh;
    Atom *requested = g->table.call;
    Atom *pair = p->run.delays.service ? pl_with_waiting(p, requested, NULL) : NULL;
    /* A negative read observes the presence node of its exact
     * variant. A covering call may have an unrelated witness. */
    if ((pred->kept & PL_SUBSUMPTIVE) && !g->negative && !g->table.refresh && !g->table.worker) {
        if (pair)
            return pl_atom_type(p, "free_of_attvar", module_goal(p, pred, g->table.call));
        Table *general = subsuming_call(p, s, pred, g->table.call);
        if (general) {
            if (general->writer && general->scope != p->owned.scope)
                return wait_for_table(p, g, general);
            reads_table(p, general);
            if (p->table_limits_set && component_limit(p, s, g, general))
                return p->run.todo != NULL;
            return consume(p, g, general);
        }
    }
    if (pair)
        g->table.call = pair;
    Table *e = insert(p, s, &s->calls, pred, g->table.call, pair != NULL, false, &fresh)->table;
    /* Recursive calls in the group being built see the current prefix.
     * Its footprint is not sealed until the fixed point is complete. */
    if (!fresh && e->writer && e->scope != p->owned.scope) {
        g->table.call = requested;
        return wait_for_table(p, g, e);
    }
    if (!fresh && !e->writer && !validated(p, e)) {
        if (refresh_below(p, g, e))
            return true;
        Table *old = e;
        abandon(s, e);
        e = insert(p, s, &s->calls, pred, g->table.call, pair != NULL, false, &fresh)->table;
        if (fresh && is_current(e)) {
            e->previous = old;
            e->counts = old->counts;
            ++e->counts.reevaluated;
        }
        if (fresh && p->journal.depth && p->journal.top && (pred->kept & PL_MONOTONIC) &&
            !old->inputs && !old->presence) {
            e->before_edit = old;
            e->savepoint = p->journal.top;
            s->run->has_edits = true;
        }
    }
    reads_table(p, e);
    if (!fresh && p->table_limits_set && component_limit(p, s, g, e))
        return p->run.todo != NULL;
    if (!fresh)
        return consume(p, g, e);
    e->linear = !pair && !g->table.worker && !(pred->kept & PL_SUBSUMPTIVE) &&
                linear_producer(pred);
    e->interpretation = p->generation;
    *f = (Producer){.parent = p->run.producer, .requested = e, .depth = p->run.depth + 1,
                    .negative = g->negative};
    p->run.producer = f;
    size_t rank = cetta_producer_stack_push(&s->run->open, e->slot);
    if (rank == SIZE_MAX)
        pl_exhausted();
    e->rank = (uint32_t)rank; /* bounded by the number of registered calls */
    if (g->table.worker)
        e->worker = pl_store_term(p, &e->storage->arena,
                                  pl_term(p, "-", g->table.call, g->table.worker));
    Goal *done = pl_goal(p, TABLE_FINISH, g->next, g->handler, g->cut);
    done->table.call = g->table.call;
    done->table.worker = g->table.worker;
    done->table.refresh = g->table.refresh;
    done->negative = g->negative;
    if (!generate(p, done, e))
        return false;
    if (p->table_limits_set && s->run->open.length == pl_table_limit(p, "max_incomplete_subgoals")) {
        Atom *head = pl_general(p, pred->name, pred->arity, &(PlMade){0});
        Atom *test = table_tripwire(p, "max_incomplete_subgoals", module_goal(p, pred, head),
                                    pl_flag_atom(p, "max_incomplete_subgoals_action"));
        p->run.todo = pl_call_atom(p, test, p->run.todo, g->handler, p->run.depth);
    }
    return p->run.todo != NULL;
}

/* Visiting the suspended continuation reuses the bindings at the
 * read. Executing its clause again would repeat any earlier effects. */
static bool resume_observer(Pl *p, Goal *done, Producer *f, Table *e) {
    if (e->growing_inputs)
        return refuse_selection(p, e);
    Observer *observer = e->waiting;
    e->waiting = observer->next;
    if (!e->waiting)
        e->last = NULL;
    f->resuming = e;
    f->current = observer->target;
    f->condition_base = p->run.conditioned;
    f->forwarded = false;
    pl_choice(p, done);
    Atom *state = pl_open_term(p->run.scan, pl_own_image(p, observer->state));
    Goal *save = pl_goal(p, TABLE_SAVE, NULL, done->handler, p->run.depth);
    /* With assignable compounds, any field can be an indirection. */
    save->capture = pl_part(p, state, 0);
    Goal *rest = pl_syntax_goal(p, pl_part(p, state, 2), save, p->run.depth);
    Goal *read = pl_goal(p, TABLE_ENTER, rest, done->handler, p->run.depth);
    read->table.predicate = e->predicate;
    read->table.call = pl_part(p, state, 1);
    read->table.refresh = read->table.checked_below = false;
    p->run.todo = read;
    return true;
}

bool pl_table_step(Pl *p, Goal *g) {
    if (g->op == TABLE_NEXT)
        return replay(p, g, g->table.source, g->table.position, g->table.end);
    if (g->op == TABLE_RESUME)
        return resume_reading(p, g);
    Tables *s = p->tables;
    Producer *f = p->run.producer;
    if (g->op == TABLE_SAVE || g->op == TABLE_JOIN)
        return save_answer(p, s, f->current, g);
    if (f->restart_after) {
        Table *other = f->restart_after;
        Goal *again = pl_goal(p, TABLE_ENTER, g->next, g->handler, g->cut);
        again->negative = g->negative;
        again->table.call = visible_call(f->requested, g->table.call);
        again->table.worker = g->table.worker;
        again->table.predicate = f->requested->predicate;
        again->table.refresh = g->table.refresh;
        again->table.checked_below = false;
        pl_tables_prune(p, f->depth - 1);
        if (other->writer)
            return wait_for_table(p, again, other);
        p->run.todo = again;
        return true;
    }
    if (f->current->remainder) {
        Table *e = f->current;
        e->remainder = false;
        f->condition_base = p->run.conditioned;
        pl_choice(p, g);
        Goal *save = pl_goal(p, TABLE_SAVE, NULL, g->handler, p->run.depth);
        save->capture = recalled(p, &s->calls.items[e->slot]);
        Atom *mark = pl_term(p, ":", pl_symbol_atom(p, "system"),
                             pl_symbol_atom(p, "answer_count_restraint"));
        p->run.todo = pl_call_atom(p, mark, save, g->handler, p->run.depth);
        return p->run.todo != NULL;
    }
    if (f->resuming) {
        f->current = f->resuming;
        f->resuming = NULL;
    }
    f->current->round_closed = true;
    if (f->current->waiting)
        return resume_observer(p, g, f, f->current);
    /* Do not run effects on a conjectural answer of an independent
     * child. Finish its component first. A back edge to an older call
     * instead joins this subtree to the ancestor's fixed point. */
    uint32_t first = f->requested->rank;
    if (cetta_producer_lowlink(&s->run->open, first) < first) {
        cetta_producer_return(&s->run->open, f->parent->requested->rank, first);
        f->parent->conditional |= f->conditional;
    } else {
        /* A fresh subtree can schedule only its own readers until
         * returning to the caller. Its pending work is a stack suffix. */
        while (s->run->pending && s->run->pending->rank >= first) {
            Table *next = s->run->pending;
            s->run->pending = next->pending;
            next->queued = false;
            if (!next->abandoned && !next->limited)
                return generate(p, g, next);
        }
        for (size_t i = first; i < s->run->open.length; ++i)
            mark_previous_answers(p, s->calls.items[s->run->open.items[i].entry].table);
        if (f->conditional && !resolve_conditions(p, s, first))
            return false;
        bool observed = false;
        for (size_t i = first; i < s->run->open.length; ++i) {
            Table *e = s->calls.items[s->run->open.items[i].entry].table;
            settle(e);
            if (e->previous && (e->retire || e->before_edit || !same_results(p, e, e->previous)))
                e->previous = NULL;
            if (e->previous && e->previous->reads)
                observed |= ((CallReads *)e->previous->reads)->observed;
        }
        if (observed)
            check_readers(p, s, false);
        while (s->run->open.length > first) {
            Table *e = s->calls.items[s->run->open.items[--s->run->open.length].entry].table;
            if (e->previous) {
                e->series = e->previous->series;
                renew_reads(s, e);
                e->previous = NULL;
            }
            cetta_producer_reads_free(&e->recorded);
            cetta_producer_dependencies_retire(&s->run->dependencies, e->rank);
            e->rank = UINT32_MAX;
            if (e->retire)
                abandon(s, e);
        }
        if (observed)
            check_readers(p, s, true);
    }
    if (!f->parent) {
        publish_handles(s);
        for (uint32_t i = s->run->first; i < s->calls.count; ++i) {
            Table *e = s->calls.items[i].table;
            if (e->writer == f->requested)
                release_writer(s, e);
        }
        s->run->first = s->calls.count;
        cetta_producer_dependencies_free(&s->run->dependencies);
    }
    p->run.producer = f->parent;
    return consume(p, g, f->requested);
}

Producer *pl_move_producers(Pl *p, Arena *pool) {
    Producer *first = NULL, **end = &first;
    for (const Producer *f = p->run.producer; f; f = f->parent, end = &(*end)->parent) {
        *end = pl_raw(pool, sizeof(*f));
        **end = *f;
    }
    return first;
}

/* No partial answer set becomes a completed table on throw or close. */
void pl_tables_prune(Pl *p, size_t depth) {
    Tables *s = p->tables;
    uint32_t first = s->calls.count;
    while (p->run.producer && p->run.producer->depth > depth) {
        Producer *f = p->run.producer;
        first = f->requested->slot;
        p->run.producer = f->parent;
    }
    while (s->run->open.length && s->run->open.items[s->run->open.length - 1].entry >= first) {
        Table *e = s->calls.items[s->run->open.items[--s->run->open.length].entry].table;
        cetta_producer_dependencies_retire(&s->run->dependencies, e->rank);
        e->rank = UINT32_MAX;
    }
    for (uint32_t i = first; i < s->calls.count; ++i) {
        Table *e = s->calls.items[i].table;
        if (!e->writer || e->scope != p->owned.scope)
            continue;
        bool restore = !e->retire && !e->abandoned && e->previous && e->previous->abandoned;
        abandon(s, e);
        release_writer(s, e);
        if (restore) {
            /* The previous read remains invalid. A later caller may
             * retry it and still compare its completed observation. */
            e->previous->abandoned = false;
            --s->abandoned;
        }
        release_fold(e);
        cetta_producer_reads_free(&e->recorded);
    }
    if (!p->run.producer) {
        s->dropped += s->storage->arena.live_bytes - s->run->frontier;
        s->run->pending = NULL;
        s->run->first = s->calls.count;
        cetta_producer_dependencies_free(&s->run->dependencies);
    }
}
