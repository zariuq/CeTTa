#define _GNU_SOURCE
#include "native/source_compiler_provider_v1.h"
#include "native/source_execution_provider_v1.h"
#include "compiled.h"
#include "src/utf8.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint32_t sort;
    uint32_t binder_sort;
} Field;

typedef struct {
    const char *name;
    const char *source_name;
    size_t source_length;
    uint16_t tag;
    uint8_t arity;
    uint32_t sort;
    const Field *fields;
    const char *const *ports;
    size_t port_offset;
} Constructor;

/* The authoring plan supplies tag macros and the complete sort inventory. */
#include "wire.h"

#ifndef PC_RETAINED_MUST
#define PC_RETAINED_MUST 0
#endif
#ifndef PC_RETAINED_ORDERED
#define PC_RETAINED_ORDERED 0
#endif
#define PC_RETAINED_CALLS (PC_RETAINED_MUST || PC_RETAINED_ORDERED)

#ifdef PC_ROOT_JOURNAL
_Thread_local PcRootJournal *pc_root_journal;
#endif
#ifdef PC_SCHEDULE_JOURNAL
_Thread_local PcScheduleJournal *pc_schedule_journal;
#endif

#if PC_RETAINED_CALLS
typedef struct {
    TbCallRun run;
    TbCallRun *parent;
    TbTerm subject;
    TbCallRunStatus status;
    bool driving;
} ClosedProbe;
#endif

typedef struct {
    pc_Ctx *ctx;
#if PC_LAZY_OBSERVER
    TbMap waiting;
#endif
#if PC_RETAINED_CALLS
    ClosedProbe *probe;
#endif
} Observation;

static void observation_free(Observation *observation) {
#if PC_LAZY_OBSERVER
    tb_map_free(&observation->waiting);
#endif
    pc_free(observation->ctx);
}

typedef struct {
    TbList replies;
    uint32_t depth;
    uint64_t work;
    bool recorded;
    TbList interrupted_replies;
    uint32_t interrupted_depth;
    bool interrupted;
} AnswerCheckpoint;

static bool natural(const char *text, size_t length, uint64_t *value) {
    uint64_t result = 0;
    if (!text || !length) return false;
    for (size_t i = 0; i < length; ++i) {
        if (text[i] < '0' || text[i] > '9') return false;
        unsigned digit = (unsigned)(text[i] - '0');
        if (result > (UINT64_MAX - digit) / 10u) return false;
        result = result * 10u + digit;
    }
    *value = result;
    return true;
}

#if PC_SCOPED_INPUT
static int hex_nibble(unsigned char ch) {
    if (ch >= '0' && ch <= '9') return ch - '0';
    if (ch >= 'a' && ch <= 'f') return ch - 'a' + 10;
    return -1;
}

static bool variable_name(const char *token, size_t length) {
    if (length % 2) return false;
    if (!length) return true;
    size_t count = length / 2;
    uint8_t *bytes = malloc(count);
    if (!bytes) return false;
    bool valid = false;
    for (size_t i = 0; i < count; ++i) {
        int high = hex_nibble((unsigned char)token[2 * i]);
        int low = hex_nibble((unsigned char)token[2 * i + 1]);
        if (high < 0 || low < 0) goto done;
        bytes[i] = (uint8_t)(16 * high + low);
    }
    for (size_t i = 0; i < count; ) {
        uint32_t scalar;
        uint32_t width;
        if (!cetta_utf8_decode_one(bytes, count, i, &scalar, &width)) goto done;
        i += width;
    }
    valid = true;
done:
    free(bytes);
    return valid;
}

static TbTerm intern_free_name(TbStore *store, const char *text, size_t length) {
    if (!text || length > (SIZE_MAX - 1) / 2) return TB_NONE;
    const uint8_t *bytes = (const uint8_t *)text;
    for (size_t i = 0; i < length; ) {
        uint32_t scalar, width;
        if (!cetta_utf8_decode_one(bytes, length, i, &scalar, &width)) return TB_NONE;
        i += width;
    }
    char *hex = malloc(2 * length + 1);
    if (!hex) return TB_NONE;
    const char digits[] = "0123456789abcdef";
    for (size_t i = 0; i < length; ++i) {
        hex[2 * i] = digits[bytes[i] >> 4];
        hex[2 * i + 1] = digits[bytes[i] & 15u];
    }
    hex[2 * length] = '\0';
    TbTerm name = tb_sym_intern_n(store, hex, 2 * length);
    free(hex);
    return name;
}

static bool read_free_declarations(TbStore *store, TbMap *names, const char *const *token,
                                   const size_t *length, size_t count, size_t *first) {
    size_t i = *first + 1;
    uint64_t entries;
    if (count - i < 2 || !natural(token[i], length[i], &entries) ||
        entries > (count - i - 2) / 2) return false;
    ++i;
    for (uint64_t j = 0; j < entries; ++j) {
        uint64_t sort;
        if (!natural(token[i], length[i], &sort) || sort >= sort_count || sort > TB_IMM_PAY) return false;
        ++i;
        TbTerm name = intern_free_name(store, token[i], length[i]);
        if (name == TB_NONE || tb_map_get(names, name) != TB_NONE) return false;
        tb_map_put(names, name, TB_INT(sort));
        ++i;
    }
    *first = i;
    return true;
}

static TbTerm scoped_variable(TbStore *store, const char *token, size_t length,
                              uint32_t sort, const uint32_t *context, size_t depth,
                              const TbMap *names) {
    if (length >= 6 && !memcmp(token, "bound:", 6)) {
        uint64_t index;
        if (!natural(token + 6, length - 6, &index) || index > TB_IMM_PAY ||
            index >= depth || context[depth - 1 - index] != sort) return TB_NONE;
        return TB_BVAR(index);
    }
    TbTerm name = TB_NONE;
    if (length >= 5 && !memcmp(token, "name:", 5))
        name = intern_free_name(store, token + 5, length - 5);
    else if (length >= 5 && !memcmp(token, "free:", 5) && variable_name(token + 5, length - 5))
        name = tb_sym_intern_n(store, token + 5, length - 5);
    if (name != TB_NONE) {
        if (names ? tb_map_get(names, name) != TB_INT(sort) : sort != external_sort) return TB_NONE;
        return tb_mk1(store, pc_TAG_PcFree_1, name);
    }
    if (names || sort != external_sort || length <= 8 || memcmp(token, "ambient:", 8)) return TB_NONE;
    if (token[8] == '0' && length > 9) return TB_NONE;
    for (size_t i = 8; i < length; ++i)
        if (token[i] < '0' || token[i] > '9') return TB_NONE;
    return tb_mk1(store, pc_TAG_PcAmbient_1, tb_sym_intern_n(store, token + 8, length - 8));
}
#endif

typedef struct {
    const Constructor *ctor;
    size_t children;
    uint8_t next;
    bool binder;
} InputFrame;

/* A pending field carries its result sort and the binder it introduces.
 * The stack restores the same lexical context when moving to a sibling. */
static TbTerm read_subject(TbStore *store, uint32_t sort, const char *const *token,
                           const size_t *length, size_t count, const TbMap *names) {
    if (!count || count > SIZE_MAX / sizeof(InputFrame)) return TB_NONE;
    InputFrame *frames = malloc(count * sizeof(*frames));
    TbTerm *children = malloc(count * sizeof(*children));
#if PC_SCOPED_INPUT
    uint32_t *context = malloc(count * sizeof(*context));
    size_t depth = 0;
#else
    (void)names;
#endif
    TbTerm result = TB_NONE;
    if (!frames || !children) goto done;
#if PC_SCOPED_INPUT
    if (!context) goto done;
#endif
    const Field root = {sort, UINT32_MAX};
    const Field *field = &root;
    size_t size = 0, used = 0;
    for (size_t i = 0; i < count; ) {
        bool binder = field->binder_sort != UINT32_MAX;
        if (binder) {
#if PC_SCOPED_INPUT
            if (!token[i] || length[i] != 6 || memcmp(token[i], "binder", 6)) goto done;
            context[depth++] = field->binder_sort;
            if (++i == count) goto done;
#else
            goto done;
#endif
        }
        uint64_t ordinal;
        const char *word = token[i];
        size_t width = length[i++];
        TbTerm term;
        if (!word) goto done;
        if (natural(word, width, &ordinal)) {
            if (ordinal >= constructor_count) goto done;
            const Constructor *ctor = &constructors[ordinal];
            if (ctor->sort != field->sort) goto done;
            if (ctor->arity) {
                if (ctor->arity > count - used || ctor->arity > count - i) goto done;
                frames[size++] = (InputFrame){ctor, used, 0, binder};
                used += ctor->arity;
                field = &ctor->fields[0];
                continue;
            }
            term = tb_sym_intern(store, ctor->name);
        } else {
#if PC_SCOPED_INPUT
            term = scoped_variable(store, word, width, field->sort, context, depth, names);
#else
            goto done;
#endif
        }
        for (;;) {
            if (term == TB_NONE) goto done;
#if PC_SCOPED_INPUT
            if (binder) {
                term = tb_mk_lam(store, term);
                if (term == TB_NONE) goto done;
                --depth;
            }
#endif
            if (!size) {
                if (i == count && tb_is_closed(store, term)) result = term;
                goto done;
            }
            InputFrame *parent = &frames[size - 1];
            children[parent->children + parent->next++] = term;
            if (parent->next < parent->ctor->arity) {
                field = &parent->ctor->fields[parent->next];
                break;
            }
            term = tb_intern(store, parent->ctor->tag, parent->ctor->arity, 0, 0,
                             children + parent->children);
            used = parent->children;
            binder = parent->binder;
            --size;
        }
    }
done:
    free(frames);
    free(children);
#if PC_SCOPED_INPUT
    free(context);
#endif
    return result;
}

#if PC_LAZY_OBSERVER
typedef struct {
    const char *const *token;
    const size_t *length;
    size_t remaining;
} Arguments;

static bool read_natural(Arguments *input, uint64_t *number) {
    if (!input->remaining || !natural(*input->token, *input->length, number)) return false;
    ++input->token;
    ++input->length;
    --input->remaining;
    return true;
}

static TbTerm read_block(TbStore *store, uint32_t sort, Arguments *input, const TbMap *names) {
    uint64_t count;
    if (!read_natural(input, &count) || !count || count > input->remaining) return TB_NONE;
    TbTerm value = read_subject(store, sort, input->token, input->length, (size_t)count, names);
    input->token += count;
    input->length += count;
    input->remaining -= count;
    return value;
}

static TbTerm intern_natural(TbStore *store, uint64_t number) {
    char text[32];
    snprintf(text, sizeof text, "%" PRIu64, number);
    return tb_sym_intern(store, text);
}

/* The loader supplies the selected entry for each requested head. An
 * omitted entry leaves the lookup unanswered. Folded is a prepared fact. */
static bool read_waiting_entries(Observation *observation, Arguments *input, const TbMap *names,
                                 uint64_t *owner, uint64_t *revision) {
    TbStore *store = &observation->ctx->S;
    uint64_t entries;
    if (!read_natural(input, owner) || !read_natural(input, revision) ||
        !read_natural(input, &entries) || entries > input->remaining / 4) return false;
    for (uint64_t i = 0; i < entries; ++i) {
        uint64_t sort, found;
        if (!read_natural(input, &sort) || sort >= sort_count ||
            !read_natural(input, &found) || found > 1) return false;
        TbTerm head = read_block(store, (uint32_t)sort, input, names);
        if (head == TB_NONE) return false;
        char label[32];
        snprintf(label, sizeof label, "PcSort%" PRIu64, sort);
        TbTerm sort_term = tb_sym_intern(store, label);
        TbTerm key = tb_mk2(store, pc_TAG_PcWaiting_2, sort_term, head);
        if (key == TB_NONE || tb_map_get(&observation->waiting, key) != TB_NONE) return false;
        TbTerm entry;
        if (found) {
            uint64_t rank;
            if (!read_natural(input, &rank)) return false;
            TbTerm body = read_block(store, (uint32_t)sort, input, names);
            if (body == TB_NONE) return false;
            entry = tb_mk2(store, pc_TAG_PcFound_2, intern_natural(store, rank), body);
        } else entry = tb_sym_intern(store, "PcFolded");
        if (entry == TB_NONE) return false;
        tb_map_put(&observation->waiting, key, entry);
    }
    return true;
}

static TbTerm waiting_entry(void *data, TbTerm key) {
    const Observation *observation = data;
    return tb_map_get(&observation->waiting, key);
}

static bool natural_before(void *data, TbTerm a, TbTerm b) {
    const Observation *observation = data;
    const TbStore *store = &observation->ctx->S;
    if (!TB_IS_SYM(a) || !TB_IS_SYM(b) ||
        TB_SYM_VAL(a) >= store->syms.len || TB_SYM_VAL(b) >= store->syms.len) return false;
    uint64_t left, right;
    return natural(store->syms.names[TB_SYM_VAL(a)], tb_sym_len(store, a), &left) &&
           natural(store->syms.names[TB_SYM_VAL(b)], tb_sym_len(store, b), &right) &&
           left < right;
}
#endif

#if PC_RETAINED_CALLS
static bool retained_closed_miss(Observation *observation, TbTerm subject) {
    pc_Ctx *ctx = observation->ctx;
    ClosedProbe *probe = observation->probe;
    if (probe->driving || (probe->run.root && probe->subject != subject)) {
        /* A different request cannot consume the suspended child's reply. */
        probe->status = TB_CALL_RUN_INVALID;
        ctx->S.exhausted = true;
        return false;
    }
    TbCallTable *parent = ctx->calls;
    ctx->calls = NULL;
    bool empty = false;
    if (!probe->run.owner) probe->status = tb_call_run_borrow_reads(&probe->run, probe->parent);
    if (probe->status == TB_CALL_RUN_DONE || probe->status == TB_CALL_RUN_PENDING) {
        bool started = probe->run.root || pc_start_ask_guest_step(ctx, &probe->run, subject);
        if (!started) probe->status = probe->run.failure ? probe->run.failure : TB_CALL_RUN_INVALID;
    }
    if (probe->status == TB_CALL_RUN_DONE || probe->status == TB_CALL_RUN_PENDING) {
        probe->subject = subject;
        probe->driving = true;
        TbCallRunStatus next = pc_advance(ctx, &probe->run);
        probe->driving = false;
        if (probe->status != TB_CALL_RUN_INVALID) probe->status = next;
        if (probe->status == TB_CALL_RUN_DONE) {
            TbList replies;
            probe->status = tb_call_run_take_answers(&probe->run, &replies);
            empty = probe->status == TB_CALL_RUN_DONE && !replies.len;
            tb_list_free(&replies);
            probe->subject = TB_NONE;
        }
    }
    ctx->calls = parent;
    /* A negative guard may use only a closed child. Force the generated
     * parent to suspend on an unfinished or failed child. The owner reads
     * the child's status before classifying this cut. */
    if (probe->status != TB_CALL_RUN_DONE) ctx->S.exhausted = true;
    return empty;
}
#endif

static bool closed_miss(void *data, TbTerm subject) {
    Observation *observation = data;
#if PC_RETAINED_CALLS
    if (observation->probe) return retained_closed_miss(observation, subject);
#endif
    pc_Ctx *ctx = observation->ctx;
    TbCallTable *parent = ctx->calls;
    ctx->calls = NULL;
    TbList menu = pc_fn_ask_guest_step(ctx, subject);
    ctx->calls = parent;
    bool empty = !ctx->S.exhausted && menu.len == 0;
    tb_list_free(&menu);
    return empty;
}

static TbList evaluate(pc_Ctx *ctx, TbTerm sort, TbTerm subject, TbTerm fuel) {
#if PC_METERED
#if PC_EVALUATE_TAKES_DEPTH
    return pc_fn_ask_evaluate(ctx, TB_INT(0), fuel, sort, subject);
#else
    return pc_fn_ask_evaluate(ctx, fuel, sort, subject);
#endif
#else
    (void)fuel;
    return pc_fn_ask_evaluate(ctx, sort, subject);
#endif
}

#if PC_METERED
typedef struct {
    TbTerm reply;
    uint32_t depth;
    TbTerm *proofs;
} RankedReply;

typedef enum { HISTORY_INVALID, HISTORY_EMPTY, HISTORY_ROOT, HISTORY_VISIT, HISTORY_BINDER, HISTORY_PROOF } HistoryKind;

typedef struct {
    TbTerm left, right;
    uint8_t next;
} ProofComparison;

typedef struct {
    const TbStore *store;
    ProofComparison *stack;
} ReplyOrder;

static const char *symbol(const TbStore *store, TbTerm term) {
    if (!TB_IS_SYM(term) || TB_SYM_VAL(term) >= store->syms.len) return "";
    return store->syms.names[TB_SYM_VAL(term)];
}

static const char *term_label(const TbStore *store, TbTerm term) {
    if (!TB_IS_NODE(term)) return symbol(store, term);
    if (term >= store->nnodes) return "";
    uint16_t tag = store->nodes[term].tag;
    return tag < sizeof(labels) / sizeof(*labels) && labels[tag] ? labels[tag] : "";
}

static bool proof_ordinal(const char *label, uint64_t *ordinal) {
    if (!strcmp(label, "PcBeta")) {
        *ordinal = 0;
        return true;
    }
    return !strncmp(label, "PcProof", 7) && natural(label + 7, strlen(label + 7), ordinal);
}

static int proof_shape_order(const char *left, uint8_t left_arity, const char *right, uint8_t right_arity) {
    uint64_t a = 0, b = 0;
    bool left_beta = !strcmp(left, "PcBeta"), right_beta = !strcmp(right, "PcBeta");
    (void)proof_ordinal(left, &a);
    (void)proof_ordinal(right, &b);
    if (a != b) return a < b ? -1 : 1;
    /* Beta has an empty list in the source key, while a rule key begins
     * with its premise count even when the rule has no premises. */
    if (left_beta != right_beta) return left_beta ? -1 : 1;
    if (!left_beta && left_arity != right_arity) return left_arity < right_arity ? -1 : 1;
    return 0;
}

static inline uint8_t premise_count(const TbStore *store, TbTerm proof) {
    if (!TB_IS_NODE(proof)) return 0u;
    uint16_t tag = store->nodes[proof].tag;
    return tag < sizeof(proof_premises) ? proof_premises[tag] : 0u;
}

/* A scoped premise carries its evidence under its local binders. The
 * capture fields that precede these ports do not choose an occurrence. */
static inline TbTerm proof_premise(const TbStore *store, TbTerm proof, uint8_t index) {
    TbTerm child = tb_kid(store, proof, store->nodes[proof].arity - premise_count(store, proof) + index);
#if PC_SCOPED_INPUT
#ifdef pc_TAG_PcPremise_1
    if (!TB_IS_NODE(child) || child >= store->nnodes ||
        !tb_has_tag_arity(store, child, pc_TAG_PcPremise_1, 1u)) return TB_NONE;
    child = tb_kid(store, child, 0u);
    while (TB_IS_NODE(child) && child < store->nnodes && tb_has_tag_arity(store, child, TB_TAG_LAM, 1u))
        child = tb_kid(store, child, 0u);
#else
    return TB_NONE;
#endif
#endif
    return child;
}

/* A premise can have an equal order key with different payload, so
 * retain the remaining sibling comparisons. */
static int compare_proofs(const ReplyOrder *order, TbTerm left, TbTerm right) {
    const TbStore *store = order->store;
    uint32_t level = 0;
    for (;;) {
        if (left != right) {
            uint8_t arity = premise_count(store, left);
            uint8_t other = premise_count(store, right);
            const char *left_label = term_label(store, left);
            int different = proof_shape_order(left_label, arity, term_label(store, right), other);
            if (different) return different;
            if (arity) {
                order->stack[level++] = (ProofComparison){left, right, 1u};
                left = proof_premise(store, left, 0u);
                right = proof_premise(store, right, 0u);
                continue;
            }
        }
        while (level && order->stack[level-1u].next == premise_count(store, order->stack[level-1u].left)) --level;
        if (!level) return 0;
        ProofComparison *frame = &order->stack[level-1u];
        uint8_t field = frame->next++;
        left = proof_premise(store, frame->left, field);
        right = proof_premise(store, frame->right, field);
    }
}

static int compare_replies(const void *left, const void *right, void *data) {
    const RankedReply *a = left, *b = right;
    if (a->depth != b->depth) return a->depth < b->depth ? -1 : 1;
    for (uint32_t i = 0; i < a->depth; ++i) {
        int order = compare_proofs(data, a->proofs[i], b->proofs[i]);
        if (order) return order;
    }
    return 0;
}

/* Read chronological contractions from the shared history. The scratch
 * stack visits inner histories before the remainder of the caller. */
static HistoryKind history_kind(const TbStore *store, const HistoryKind *kinds, TbTerm term) {
    if (TB_IS_NODE(term)) return term < store->nnodes ? kinds[term] : HISTORY_INVALID;
    return !strcmp(symbol(store, term), "PcEnd") ? HISTORY_EMPTY : HISTORY_INVALID;
}

static bool valid_history(HistoryKind kind) {
    return kind != HISTORY_INVALID && kind != HISTORY_PROOF;
}

static bool valid_proof(const TbStore *store, const HistoryKind *kinds, TbTerm term) {
    if (TB_IS_NODE(term)) return history_kind(store, kinds, term) == HISTORY_PROOF;
    uint64_t ordinal;
    const char *label = symbol(store, term);
    return strncmp(label, "PcProof", 7u) == 0 && proof_ordinal(label, &ordinal);
}

/* Mark empty administrative subhistories once, in allocation order. An
 * edge to an empty shared subgraph contributes no guest occurrence. */
static void index_histories_from(const TbStore *store, HistoryKind *kinds, TbTerm first) {
    for (TbTerm id = first; id < store->nnodes; ++id) {
        const TbNode *node = &store->nodes[id];
        const TbTerm *children = tb_kids(store, node);
        const char *label = term_label(store, id);
        uint64_t ordinal;
        if (!strcmp(label, "PcRoot") && node->arity == 2) {
            if (valid_proof(store, kinds, children[0]) &&
                valid_history(history_kind(store, kinds, children[1]))) kinds[id] = HISTORY_ROOT;
        } else if (!strcmp(label, "PcVisit") && node->arity == 3) {
            HistoryKind first = history_kind(store, kinds, children[1]);
            HistoryKind rest = history_kind(store, kinds, children[2]);
            if (valid_history(first) && valid_history(rest))
                kinds[id] = first == HISTORY_EMPTY && rest == HISTORY_EMPTY ? HISTORY_EMPTY : HISTORY_VISIT;
        } else if (node->tag == TB_TAG_LAM && node->arity == 1) {
            HistoryKind inner = history_kind(store, kinds, children[0]);
            if (valid_history(inner)) kinds[id] = inner == HISTORY_EMPTY ? HISTORY_EMPTY : HISTORY_BINDER;
        } else if (proof_ordinal(label, &ordinal)) {
            bool valid = true;
            if (!strcmp(label, "PcBeta")) valid = node->arity == 2u;
            else {
                uint8_t count = premise_count(store, id);
                valid = count <= node->arity;
                for (uint8_t i = 0; i < count && valid; ++i)
                    valid = valid_proof(store, kinds, proof_premise(store, id, i));
            }
            if (valid) kinds[id] = HISTORY_PROOF;
        }
    }
}

static bool read_proofs(const TbStore *store, const HistoryKind *kinds, TbTerm history,
                        TbTerm *proofs, uint32_t depth, TbTerm *stack) {
    size_t pending = 0;
    uint32_t seen = 0;
    stack[pending++] = history;
    while (pending) {
        TbTerm here = stack[--pending];
        HistoryKind kind = history_kind(store, kinds, here);
        if (!valid_history(kind)) return false;
        if (kind == HISTORY_EMPTY) continue;
        const TbTerm *children = tb_kids(store, &store->nodes[here]);
        if (kind == HISTORY_ROOT) {
            if (seen == depth) return false;
            proofs[seen++] = children[0];
            stack[pending++] = children[1];
        } else if (kind == HISTORY_VISIT) {
            stack[pending++] = children[2];
            stack[pending++] = children[1];
        } else {
            stack[pending++] = children[0];
        }
    }
    return seen == depth;
}

/* The old certified prefix survives an incomplete wave. A completed wave
 * contains every lower-depth answer as well as the new layer. */
typedef enum { WAVE_ORDERED, WAVE_UNAVAILABLE, WAVE_INVALID } WaveStatus;

static inline WaveStatus order_wave(TbStore *store, TbList *wave, uint32_t depth, uint64_t quota,
                                    const TbList *prior, bool *more) {
    *more = false;
    if (!wave->len) return prior && prior->len ? WAVE_INVALID : WAVE_ORDERED;
    size_t scratch = store->nnodes;
    if (scratch >= SIZE_MAX / sizeof(TbTerm) || scratch > SIZE_MAX / sizeof(ProofComparison)) return WAVE_UNAVAILABLE;
    RankedReply *ranks = calloc(wave->len, sizeof(*ranks));
    HistoryKind *kinds = calloc(store->nnodes, sizeof(*kinds));
    TbTerm *stack = malloc((scratch + 1u) * sizeof(*stack));
    ReplyOrder order = {.store = store};
    uint32_t used = 0;
    WaveStatus status = WAVE_UNAVAILABLE;
    if (!ranks || !kinds || !stack) goto done;
    status = WAVE_INVALID;
    index_histories_from(store, kinds, 1u);
    for (uint32_t i = 0; i < wave->len; ++i) {
        TbTerm reply = wave->items[i];
        if (!tb_has_results(store, reply, 4)) goto done;
        TbTerm fuel = tb_result_field(store, reply, 4, 2);
        if (!TB_IS_INT(fuel) || TB_INT_VAL(fuel) > depth) goto done;
        const char *outcome = symbol(store, tb_result_field(store, reply, 4, 3));
        if (!strcmp(outcome, "PcPending")) {
            if (TB_INT_VAL(fuel)) goto done;
            *more = true;
            continue;
        }
        if (strcmp(outcome, "PcDone")) goto done;
        RankedReply *rank = &ranks[used++];
        rank->reply = reply;
        rank->depth = depth - TB_INT_VAL(fuel);
        if (rank->depth) {
            rank->proofs = calloc(rank->depth, sizeof(*rank->proofs));
            if (!rank->proofs) {
                status = WAVE_UNAVAILABLE;
                goto done;
            }
        }
        if (!read_proofs(store, kinds, tb_result_field(store, reply, 4, 1), rank->proofs, rank->depth, stack)) goto done;
    }
    if (used > 1u) {
        order.stack = malloc(scratch * sizeof(*order.stack));
        if (!order.stack) {
            status = WAVE_UNAVAILABLE;
            goto done;
        }
        qsort_r(ranks, used, sizeof(*ranks), compare_replies, &order);
        for (uint32_t i = 1; i < used; ++i)
            if (!compare_replies(&ranks[i - 1], &ranks[i], &order)) goto done;
    }
    uint32_t count = quota < used ? (uint32_t)quota : used;
    if (prior) {
        if (prior->len > count) goto done;
        for (uint32_t i = 0; i < prior->len; ++i) {
            TbTerm old = prior->items[i], reply = ranks[i].reply;
            if (tb_result_field(store, old, 4, 0) != tb_result_field(store, reply, 4, 0)) goto done;
            TbTerm history = tb_result_field(store, old, 4, 1);
            if (history == tb_result_field(store, reply, 4, 1)) continue;
            /* Budget fields can change, and history wrappers may group
             * the same chronological proof uses in a different way. */
            uint32_t visits = ranks[i].depth;
            TbTerm *earlier = visits ? calloc(visits, sizeof(*earlier)) : NULL;
            if (visits && !earlier) {
                status = WAVE_UNAVAILABLE;
                goto done;
            }
            bool same = read_proofs(store, kinds, history, earlier, visits, stack) &&
                (!visits || !memcmp(earlier, ranks[i].proofs, visits * sizeof(*earlier)));
            free(earlier);
            if (!same) goto done;
        }
    }
    wave->len = count;
    for (uint32_t i = 0; i < wave->len; ++i) wave->items[i] = ranks[i].reply;
    status = WAVE_ORDERED;
done:
    if (ranks) for (uint32_t i = 0; i < used; ++i) free(ranks[i].proofs);
    free(order.stack);
    free(stack);
    free(kinds);
    free(ranks);
    return status;
}

static bool query_ordered(pc_Ctx *ctx, TbTerm sort, TbTerm subject, uint64_t allowance, uint64_t quota,
                          TbList *published, const char **status, AnswerCheckpoint *checkpoint) {
    *status = quota ? "pending" : "satisfied";
    if (!allowance || !quota) return true;
    for (uint32_t depth = 0; depth <= TB_IMM_PAY; ++depth) {
        TbList wave = evaluate(ctx, sort, subject, TB_INT(depth));
        if (ctx->S.exhausted) {
            if (checkpoint) {
                checkpoint->interrupted_replies = wave;
                checkpoint->interrupted_depth = depth;
                checkpoint->interrupted = true;
            } else {
                tb_list_free(&wave);
            }
            return true;
        }
        if (checkpoint) {
            tb_list_free(&checkpoint->replies);
            checkpoint->replies = tb_list_copy(&wave);
            checkpoint->depth = depth;
            checkpoint->work = ctx->S.work_used;
            checkpoint->recorded = true;
        }
        bool more;
        if (order_wave(&ctx->S, &wave, depth, quota, NULL, &more) != WAVE_ORDERED) {
            tb_list_free(&wave);
            return false;
        }
        tb_list_free(published);
        *published = wave;
        if (published->len == quota || !more) {
            *status = published->len == quota ? "satisfied" : "exhausted";
            return true;
        }
    }
    return true;
}
#endif

static void write_string(FILE *out, const char *value) {
    fputc('"', out);
    for (const unsigned char *p = (const unsigned char *)value; *p; ++p) {
        if (*p == '"' || *p == '\\') fputc('\\', out);
        if (*p < 0x20u) fprintf(out, "\\u%04x", (unsigned)*p);
        else fputc(*p, out);
    }
    fputc('"', out);
}

static bool write_ref(FILE *out, const TbStore *store, TbTerm term, bool *reachable) {
    if (TB_IS_SYM(term) && TB_SYM_VAL(term) < store->syms.len) {
        write_string(out, store->syms.names[TB_SYM_VAL(term)]);
        return true;
    }
    if (TB_IS_BVAR(term)) {
        fprintf(out, "[\"bound\",%" PRIu32 "]", TB_BVAR_VAL(term));
        return true;
    }
    if (!TB_IS_NODE(term) || term >= store->nnodes) return false;
    reachable[term] = true;
    fprintf(out, "%" PRIu32, term);
    return true;
}

static bool opened_level(const TbStore *store, const TbNode *node, uint32_t *level) {
#if defined(pc_TAG_fv_1) && defined(pc_TAG_lv_1)
    if (node->tag != pc_TAG_fv_1 || node->arity != 1) return false;
    TbTerm variable = tb_kids(store, node)[0];
    if (!TB_IS_NODE(variable) || variable >= store->nnodes) return false;
    const TbNode *named = &store->nodes[variable];
    if (named->tag != pc_TAG_lv_1 || named->arity != 1) return false;
    TbTerm index = tb_kids(store, named)[0];
    if (!TB_IS_INT(index)) return false;
    *level = TB_INT_VAL(index);
    return true;
#else
    (void)store;
    (void)node;
    (void)level;
    return false;
#endif
}

static bool write_dag(FILE *out, const TbStore *store, bool *reachable, bool opened) {
    for (uint32_t id = store->nnodes; id > 1u; ) {
        --id;
        if (!reachable[id]) continue;
        const TbNode *node = &store->nodes[id];
        uint32_t level;
        if (opened && opened_level(store, node, &level)) continue;
        const TbTerm *args = tb_kids(store, node);
        for (uint32_t j = 0; j < node->arity; ++j) {
            if (!TB_IS_NODE(args[j])) continue;
            if (args[j] >= id) return false;
            reachable[args[j]] = true;
        }
    }
    fputc('[', out);
    bool comma = false;
    for (uint32_t id = 1u; id < store->nnodes; ++id) {
        if (!reachable[id]) continue;
        const TbNode *node = &store->nodes[id];
        if (comma) fputc(',', out);
        comma = true;
        uint32_t level;
        if (opened && opened_level(store, node, &level)) {
            fprintf(out, "[%" PRIu32 ",\"PcOpened\",[\"%" PRIu32 "\"]]", id, level);
            continue;
        }
        if (node->tag >= sizeof(labels) / sizeof(labels[0]) || !labels[node->tag]) return false;
        fprintf(out, "[%" PRIu32 ",", id);
        write_string(out, labels[node->tag]);
        fputs(",[", out);
        const TbTerm *args = tb_kids(store, node);
        for (uint32_t j = 0; j < node->arity; ++j) {
            if (j) fputc(',', out);
            if (!write_ref(out, store, args[j], reachable)) return false;
        }
        fputs("]]", out);
    }
    fputc(']', out);
    return !ferror(out);
}

static bool write_reply(FILE *out, const TbStore *store, TbTerm result,
                        unsigned arity, bool budgeted, bool *reachable) {
    if (!tb_has_results(store, result, arity)) return false;
    TbTerm value = tb_result_field(store, result, arity, 0);
    TbTerm history = tb_result_field(store, result, arity, 1);
    if (PC_SCOPED_INPUT && (!tb_is_closed(store, value) || !tb_is_closed(store, history))) return false;
    if (!write_ref(out, store, value, reachable)) return false;
    fputc(',', out);
    if (!write_ref(out, store, history, reachable)) return false;
    if (budgeted) {
#if PC_METERED
        if (arity != 4u) return false;
        TbTerm fuel = tb_result_field(store, result, 4u, 2);
        TbTerm reply_status = tb_result_field(store, result, 4u, 3);
        if (!TB_IS_INT(fuel) || !TB_IS_SYM(reply_status) || TB_SYM_VAL(reply_status) >= store->syms.len) return false;
        const char *label = store->syms.names[TB_SYM_VAL(reply_status)];
        if (!strcmp(label, "PcDone")) label = "done";
        else if (!strcmp(label, "PcPending")) label = "guest-pending";
        else return false;
        fprintf(out, ",%" PRIu32 ",", TB_INT_VAL(fuel));
        write_string(out, label);
#else
        return false;
#endif
    }
    return !ferror(out);
}

static bool write_replies(FILE *out, const TbStore *store, const TbList *answers,
                          unsigned arity, bool budgeted, bool *reachable) {
    fputc('[', out);
    for (uint32_t i = 0; i < answers->len; ++i) {
        if (i) fputc(',', out);
        fputc('[', out);
        if (!write_reply(out, store, answers->items[i], arity, budgeted, reachable)) return false;
        fputc(']', out);
    }
    fputc(']', out);
    return !ferror(out);
}

#if PC_ROOT_ONLY && !PC_CALL_SUMMARY
/* Stopping at guest depth zero exposes the next source decision. A
   root-only word has no caller continuation to include in the key. */
static bool root_decision(pc_Ctx *ctx, TbTerm sort, TbTerm subject, bool *value, bool *step) {
    TbList replies = evaluate(ctx, sort, subject, TB_INT(0));
    *value = *step = false;
    bool valid = !ctx->S.exhausted;
    for (uint32_t i = 0; valid && i < replies.len; ++i) {
        TbTerm reply = replies.items[i];
        if (!tb_has_results(&ctx->S, reply, 4) ||
            tb_result_field(&ctx->S, reply, 4, 0) != subject ||
            tb_result_field(&ctx->S, reply, 4, 2) != TB_INT(0)) {
            valid = false;
            break;
        }
        TbTerm status = tb_result_field(&ctx->S, reply, 4, 3);
        if (!TB_IS_SYM(status) || TB_SYM_VAL(status) >= ctx->S.syms.len) {
            valid = false;
            break;
        }
        const char *label = ctx->S.syms.names[TB_SYM_VAL(status)];
        if (!strcmp(label, "PcDone")) *value = true;
        else if (!strcmp(label, "PcPending")) *step = true;
        else valid = false;
    }
    tb_list_free(&replies);
    return valid && !(*value && *step);
}
#endif

static bool write_report(FILE *out, const TbStore *store, const TbList *answers,
                         uint64_t allowance, unsigned arity, bool budgeted, const char *status,
                         const AnswerCheckpoint *checkpoint) {
    bool *reachable = calloc(store->nnodes, sizeof(*reachable));
    if (!reachable) return false;
    bool success = false;
    uint64_t work = store->work_used > allowance ? allowance : store->work_used;
    fprintf(out, "[\"%s\",%" PRIu64 ",", status, work);
    if (!write_replies(out, store, answers, arity, budgeted, reachable)) goto done;
    fputc(',', out);
    if (checkpoint) {
        if (checkpoint->recorded) {
            fprintf(out, "[%" PRIu32 ",%" PRIu64 ",", checkpoint->depth, checkpoint->work);
            if (!write_replies(out, store, &checkpoint->replies, 4u, true, reachable)) goto done;
            fputc(']', out);
        } else {
            fputs("null", out);
        }
        fputc(',', out);
        if (checkpoint->interrupted) {
            fprintf(out, "[%" PRIu32 ",", checkpoint->interrupted_depth);
            if (!write_replies(out, store, &checkpoint->interrupted_replies, 4u, true, reachable)) goto done;
            fputc(']', out);
        } else {
            fputs("null", out);
        }
        fputc(',', out);
    }
    if (!write_dag(out, store, reachable, false)) goto done;
    fputc(']', out);
    success = !ferror(out);
done:
    free(reachable);
    return success;
}

static int literal_report(const char *report, char **response, size_t *size) {
    *response = strdup(report);
    if (!*response) return 0;
    *size = strlen(*response);
    return 1;
}

#if PC_RETAINED_CALLS
#include "private_call_retained.inc"
#endif

#if PC_CALL_SUMMARY || PC_ROOT_ONLY
#include "private_call_graph.inc"
#endif

#if PC_RETAINED_ORDERED
#include "private_call_ordered.inc"
#endif

#if PC_RETAINED_CALLS
#include "private_call_execution.inc"
#endif

#if defined(PC_ROOT_JOURNAL) || defined(PC_SCHEDULE_JOURNAL)
static bool write_root_reply(FILE *out, const TbStore *store, TbTerm answer, bool *reachable) {
    if (!tb_has_results(store, answer, 2)) return false;
    if (!write_ref(out, store, tb_result_field(store, answer, 2, 0), reachable)) return false;
    fputc(',', out);
    return write_ref(out, store, tb_result_field(store, answer, 2, 1), reachable);
}
#endif

#ifdef PC_ROOT_JOURNAL

static bool write_journal(FILE *out, const TbStore *store, TbTerm subject, const TbList *answers,
                          const PcRootJournal *journal, uint64_t allowance, bool handles) {
    bool *reachable = calloc(store->nnodes, sizeof(*reachable));
    if (!reachable) return false;
    bool complete = false;
    uint64_t work = store->work_used > allowance ? allowance : store->work_used;
    const char *status = store->exhausted || !allowance ? "pending" : "table-closed";
    if (handles) fputc('[', out);
    fprintf(out, "[\"%s\",%" PRIu64 ",", status, work);
    if (!write_ref(out, store, subject, reachable)) goto done;
    fputs(",[", out);
    for (size_t i = 0; i < journal->size; ++i) {
        PcJournalEntry entry = journal->entries[i];
        if (i) fputc(',', out);
        fputc('[', out);
        if (!write_ref(out, store, entry.subject, reachable)) goto done;
        if (entry.answer != TB_NONE) {
            fputc(',', out);
            if (!write_root_reply(out, store, entry.answer, reachable)) goto done;
        }
        fputc(']', out);
    }
    fputs("],[", out);
    for (uint32_t i = 0; i < answers->len; ++i) {
        if (i) fputc(',', out);
        fputc('[', out);
        if (!write_root_reply(out, store, answers->items[i], reachable)) goto done;
        fputc(']', out);
    }
    fputs("],", out);
    if (!write_dag(out, store, reachable, false)) goto done;
    fputc(']', out);
    if (handles) {
        /* These are the same identities used by the scheduler journal.
         * Their order is exactly the order of the decoded entries above. */
        fputs(",[", out);
        for (size_t i = 0; i < journal->size; ++i) {
            PcJournalEntry entry = journal->entries[i];
            if (i) fputc(',', out);
            fprintf(out, "[%" PRIu32, entry.subject);
            if (entry.answer != TB_NONE) fprintf(out, ",%" PRIu32, entry.answer);
            fputc(']', out);
        }
        fputs("]]", out);
    }
    complete = !ferror(out);
done:
    free(reachable);
    return complete;
}

static int root_journal(pc_Ctx *ctx, TbTerm subject, uint64_t allowance, char **response, size_t *size,
                        bool handles) {
    PcRootJournal journal = {0};
    PcRootJournal *saved = pc_root_journal;
    pc_root_journal = &journal;
    TbList answers = allowance ? pc_fn_ask_guest_step(ctx, subject) : (TbList){0};
    pc_root_journal = saved;
    *response = NULL;
    *size = 0;
    FILE *out = journal.failed ? NULL : open_memstream(response, size);
    bool complete = out && write_journal(out, &ctx->S, subject, &answers, &journal, allowance, handles);
    if (out && fclose(out)) complete = false;
    tb_list_free(&answers);
    free(journal.entries);
    if (!complete) {
        free(*response);
        *response = NULL;
    }
    return complete;
}
#endif

#ifdef PC_SCHEDULE_JOURNAL
static int observe(const char *operation, const char *const *args,
                   const size_t *lengths, size_t count, char **response, size_t *size);

static bool write_caller_terms(FILE *out, const TbStore *store, const PcScheduleJournal *journal, bool *reachable) {
    TbSet operands = {0}, replies = {0};
    bool complete = false, comma = false;
    fputs(caller_roles, out);
    fputs(",[", out);
    for (size_t i = 0; i < journal->length; ++i) {
        const PcScheduleEvent *event = &journal->events[i];
        if (event->mode == PC_GUEST_MODE) continue;
        if (event->kind == PC_CALL_NEW) {
            if (event->count != 3 && event->count != 4) goto done;
            for (uint32_t j = event->count - 2; j < event->count; ++j) {
                TbTerm operand = event->terms[j];
                if (tb_set_has(&operands, operand)) continue;
                tb_set_add(&operands, operand);
                if (comma) fputc(',', out);
                comma = true;
                fprintf(out, "[%" PRIu32 ",", operand);
                if (!write_ref(out, store, operand, reachable)) goto done;
                fputc(']', out);
            }
        } else if (event->kind == PC_CALL_YIELD) {
            TbTerm reply = event->term;
            if (tb_set_has(&replies, reply)) continue;
            tb_set_add(&replies, reply);
            if (comma) fputc(',', out);
            comma = true;
            fprintf(out, "[%" PRIu32 ",", reply);
            if (!write_reply(out, store, reply, 4u, true, reachable)) goto done;
            fputc(']', out);
        }
    }
    fputc(']', out);
    complete = !ferror(out);
done:
    tb_set_free(&operands);
    tb_set_free(&replies);
    return complete;
}

/* Serialize root terms from the same run as the schedule. The full view
 * includes calls in the evaluator's table and isolated closed-miss probes. */
static bool write_root_terms(FILE *out, const TbStore *store, const PcScheduleJournal *journal, bool full, bool callers) {
    bool *reachable = calloc(store->nnodes, sizeof(*reachable));
    if (!reachable) return false;
    TbSet subjects = {0}, replies = {0};
    bool complete = false, comma = false;
    size_t depth = 0;
    fputc('[', out);
    if (full) fprintf(out, "%" PRIu32 ",", (uint32_t)PC_GUEST_MODE);
    fputc('[', out);
    for (size_t i = 0; i < journal->length; ++i) {
        const PcScheduleEvent *event = &journal->events[i];
        if (event->kind == PC_TABLE_OPEN) {
            ++depth;
        } else if (event->kind == PC_TABLE_FINISH) {
            if (!depth) goto done;
            --depth;
        } else if ((full ? event->mode == PC_GUEST_MODE : depth > 1) && event->kind == PC_CALL_NEW) {
            if (event->count != 1) goto done;
            TbTerm subject = event->terms[0];
            if (tb_set_has(&subjects, subject)) continue;
            tb_set_add(&subjects, subject);
            if (comma) fputc(',', out);
            comma = true;
            fprintf(out, "[%" PRIu32 ",", subject);
            if (!write_ref(out, store, subject, reachable)) goto done;
            fputc(']', out);
        } else if ((full ? event->mode == PC_GUEST_MODE : depth > 1) && event->kind == PC_CALL_YIELD) {
            TbTerm reply = event->term;
            if (tb_set_has(&replies, reply)) continue;
            tb_set_add(&replies, reply);
            if (comma) fputc(',', out);
            comma = true;
            fprintf(out, "[%" PRIu32 ",", reply);
            if (!write_root_reply(out, store, reply, reachable)) goto done;
            fputc(']', out);
        }
    }
    fputs("],", out);
    if (callers) {
        if (!write_caller_terms(out, store, journal, reachable)) goto done;
        fputc(',', out);
    }
    if (depth || !write_dag(out, store, reachable, PC_SCOPED_INPUT)) goto done;
    fputc(']', out);
    complete = !ferror(out);
done:
    tb_set_free(&subjects);
    tb_set_free(&replies);
    free(reachable);
    return complete;
}

static void write_call_terms(FILE *out, const PcScheduleEvent *event) {
    fputc('[', out);
    for (uint32_t i = 0; i < event->count; ++i) {
        if (i) fputc(',', out);
        fprintf(out, "%" PRIu32, event->terms[i]);
    }
    fputc(']', out);
}

static void write_schedule(FILE *out, const PcScheduleJournal *journal) {
    fputc('[', out);
    for (size_t i = 0; i < journal->length; ++i) {
        const PcScheduleEvent *event = &journal->events[i];
        if (i) fputc(',', out);
        switch (event->kind) {
        case PC_TABLE_OPEN: fputs("[\"open\"]", out); break;
        case PC_CALL_NEW:
            fprintf(out, "[\"request\",%zu,%" PRIu32 ",%" PRIu32 ",", event->slot, event->mode, event->term);
            write_call_terms(out, event);
            fputc(']', out);
            break;
        case PC_CALL_READ: fprintf(out, "[\"read\",%zu,%" PRIu32 "]", event->slot, event->count); break;
        case PC_CALL_POLL: fprintf(out, "[\"poll\",%zu]", event->slot); break;
        case PC_CALL_DRAIN: fputs("[\"drain\"]", out); break;
        case PC_CALL_YIELD: fprintf(out, "[\"yield\",%zu,%" PRIu32 "]", event->slot, event->term); break;
        case PC_TABLE_FINISH:
            fprintf(out, "[\"finish\",%zu,", event->slot);
            write_call_terms(out, event);
            fputc(']', out);
            break;
        case PC_WORK_TICK: fputs(event->term ? "[\"tick\",true]" : "[\"tick\",false]", out); break;
        }
    }
    fputc(']', out);
}

static int observe_schedule(const char *operation, const char *const *args, const size_t *lengths, size_t count,
                            char **response, size_t *size) {
    PcScheduleJournal journal = {0};
    PcScheduleJournal *saved = pc_schedule_journal;
    pc_schedule_journal = &journal;
    char *report = NULL;
    size_t report_size = 0;
    int observed = observe(operation, args, lengths, count, &report, &report_size);
    pc_schedule_journal = saved;
    bool complete = false;
    *response = NULL;
    *size = 0;
    if (observed && report && !journal.failed && !journal.depth) {
        if (!strncmp(report, "[\"refused\"", 10)) {
            *response = report;
            *size = report_size;
            report = NULL;
            complete = true;
        } else {
            FILE *out = open_memstream(response, size);
            if (out) {
                fputc('[', out);
                fwrite(report, 1, report_size, out);
                fputc(',', out);
                write_schedule(out, &journal);
                fputc(']', out);
                complete = !ferror(out);
                if (fclose(out)) complete = false;
            }
        }
    }
    free(report);
    for (size_t i = 0; i < journal.length; ++i) free(journal.events[i].terms);
    free(journal.events);
    free(journal.tables);
    if (!complete) {
        free(*response);
        *response = NULL;
    }
    return complete;
}
#endif

static int observe(const char *operation, const char *const *args,
                   const size_t *lengths, size_t count, char **response, size_t *size) {
    if (!strcmp(operation, "private-call-layout")) {
        if (count || !*authored_layout) return 0;
        return literal_report(authored_layout, response, size);
    }
    if (!strcmp(operation, "observe-private-answer-schedule")) {
#ifdef PC_SCHEDULE_JOURNAL
        return observe_schedule("observe-private-answer-checkpoint", args, lengths, count, response, size);
#else
        return literal_report("[\"refused\",\"the installed artifact has no schedule journal\"]", response, size);
#endif
    }
    if (!strcmp(operation, "observe-private-nested-roots")) {
#ifdef PC_SCHEDULE_JOURNAL
        return observe_schedule("observe-private-nested-root-checkpoint", args, lengths, count, response, size);
#else
        return literal_report("[\"refused\",\"the installed artifact has no schedule journal\"]", response, size);
#endif
    }
    if (!strcmp(operation, "observe-private-root-calls")) {
#ifdef PC_SCHEDULE_JOURNAL
        return observe_schedule("observe-private-root-call-checkpoint", args, lengths, count, response, size);
#else
        return literal_report("[\"refused\",\"the installed artifact has no schedule journal\"]", response, size);
#endif
    }
    if (!strcmp(operation, "observe-private-caller-schedule")) {
#ifdef PC_SCHEDULE_JOURNAL
        return observe_schedule("observe-private-caller-checkpoint", args, lengths, count, response, size);
#else
        return literal_report("[\"refused\",\"the installed artifact has no schedule journal\"]", response, size);
#endif
    }
    if (!strcmp(operation, "observe-private-root-scans")) {
#if defined(PC_SCHEDULE_JOURNAL) && defined(PC_ROOT_JOURNAL)
        return observe_schedule("observe-private-root-handles", args, lengths, count, response, size);
#else
        return literal_report("[\"refused\",\"the installed artifact has no root scan journal\"]", response, size);
#endif
    }
    bool budgeted = !strcmp(operation, "observe-private-calls-budgeted");
    bool must = !strcmp(operation, "observe-private-must-graph");
    bool head = !strcmp(operation, "observe-private-head");
    bool compare = !strcmp(operation, "observe-private-comparison");
    bool lazy = compare || !strcmp(operation, "observe-private-lazy-step");
    bool callers = !strcmp(operation, "observe-private-caller-checkpoint");
    bool full_roots = callers || !strcmp(operation, "observe-private-root-call-checkpoint");
    bool record_roots = full_roots || !strcmp(operation, "observe-private-nested-root-checkpoint");
#ifndef PC_SCHEDULE_JOURNAL
    if (record_roots) return 0;
#else
    if (record_roots && !pc_schedule_journal) return 0;
#endif
    bool record_checkpoint = record_roots || !strcmp(operation, "observe-private-answer-checkpoint");
    bool ordered = record_checkpoint || !strcmp(operation, "observe-private-calls-ordered");
    bool handles = !strcmp(operation, "observe-private-root-handles");
    bool journal = handles || !strcmp(operation, "observe-private-root-journal");
    if (!journal && !ordered && !budgeted && !must && !head && !lazy && strcmp(operation, "observe-private-calls")) return 0;
#if !PC_LAZY_OBSERVER
    if (lazy) return literal_report("[\"refused\",\"the installed artifact has no lazy comparison\"]", response, size);
#endif
#if !PC_COMPARE_OBSERVER
    if (compare) return literal_report("[\"refused\",\"the installed artifact has no structural comparison\"]", response, size);
#endif
#if !PC_HEAD_OBSERVER
    if (head) return literal_report("[\"refused\",\"the installed artifact has no head observer\"]", response, size);
#endif
    if (must && !PC_ROOT_ONLY && !PC_CALL_SUMMARY)
        return literal_report("[\"refused\",\"the installed artifact has no all-path call summary\"]", response, size);
#ifndef PC_ROOT_JOURNAL
    if (journal) return literal_report("[\"refused\",\"the installed artifact has no root journal\"]", response, size);
#endif
    if ((budgeted || ordered) && !PC_METERED)
        return literal_report("[\"refused\",\"the installed artifact has no guest meter\"]", response, size);
    size_t subject_at = budgeted || ordered ? 3 : 2;
    if (count <= subject_at) return 0;
    uint64_t sort, allowance;
    if (!natural(args[0], lengths[0], &sort) || sort >= sort_count) return 0;
    if (!natural(args[1], lengths[1], &allowance))
        return literal_report("[\"refused\",\"native work exceeds its unsigned integer representation\"]", response, size);
#if PC_METERED
    uint64_t guest_allowance = 0;
    if (budgeted && (!natural(args[2], lengths[2], &guest_allowance) || guest_allowance > TB_IMM_PAY))
        return literal_report("[\"refused\",\"guest allowance exceeds its native integer representation\"]", response, size);
    uint64_t quota = UINT64_MAX;
    if (ordered && (lengths[2] != 3 || memcmp(args[2], "all", 3)) &&
        !natural(args[2], lengths[2], &quota)) return 0;
#endif
    pc_Ctx ctx;
    Observation observation = {.ctx = &ctx};
    pc_init(&ctx, 64);
    ctx.host_ud = &observation;
    ctx.rel_closed_miss = closed_miss;
    const TbMap *declared = NULL;
#if PC_SCOPED_INPUT
    TbMap names = {0};
    if (args[subject_at] && lengths[subject_at] == 5 && !memcmp(args[subject_at], "using", 5)) {
        if (!read_free_declarations(&ctx.S, &names, args, lengths, count, &subject_at)) {
            tb_map_free(&names);
            observation_free(&observation);
            return literal_report("[\"refused\",\"invalid external declarations\"]", response, size);
        }
        declared = &names;
    }
#elif PC_LAZY_OBSERVER
    if (lazy && count - subject_at >= 2 && lengths[subject_at] == 5 && args[subject_at] &&
        !memcmp(args[subject_at], "using", 5) && lengths[subject_at + 1] == 1 &&
        args[subject_at + 1] && args[subject_at + 1][0] == '0') subject_at += 2;
#endif
    TbTerm subject = TB_NONE;
    uint64_t owner = 0, revision = 0;
#if PC_LAZY_OBSERVER
    TbTerm right = TB_NONE;
    if (lazy) {
        Arguments input = {args + subject_at, lengths + subject_at, count - subject_at};
        if (read_waiting_entries(&observation, &input, declared, &owner, &revision)) {
            subject = read_block(&ctx.S, (uint32_t)sort, &input, declared);
            right = read_block(&ctx.S, (uint32_t)sort, &input, declared);
            if (right == TB_NONE || input.remaining) subject = TB_NONE;
        }
        ctx.rel_waiting_entries = waiting_entry;
        ctx.rel_natural_before = natural_before;
    } else
#endif
    subject = read_subject(&ctx.S, (uint32_t)sort, args + subject_at,
                           lengths + subject_at, count - subject_at, declared);
#if PC_SCOPED_INPUT
    if (declared) tb_map_free(&names);
#endif
    if (subject == TB_NONE) {
        observation_free(&observation);
        if (lazy) return literal_report("[\"refused\",\"invalid comparison subject or prepared snapshot\"]", response, size);
        return literal_report("[\"refused\",\"input is outside its declared constructor sort\"]", response, size);
    }
    ctx.S.work_limit = allowance;
#ifdef PC_ROOT_JOURNAL
    if (journal) {
        int observed = root_journal(&ctx, subject, allowance, response, size, handles);
        observation_free(&observation);
        return observed;
    }
#endif
    char sort_name[32];
    snprintf(sort_name, sizeof sort_name, "PcSort%" PRIu64, sort);
    TbTerm at_sort = tb_sym_intern(&ctx.S, sort_name);
#if PC_ROOT_ONLY || PC_CALL_SUMMARY
    if (must) {
        int observed = observe_call_graph(&ctx, at_sort, subject, realloc, response, size);
        observation_free(&observation);
        return observed;
    }
#endif
#if PC_WORD_FRONTIER
    if (ordered && !record_checkpoint) {
        int observed = observe_word_frontier(&observation, at_sort, subject, allowance, quota, response, size);
        observation_free(&observation);
        return observed;
    }
#endif
    TbList answers = {0};
    AnswerCheckpoint snapshot = {0};
    AnswerCheckpoint *checkpoint = record_checkpoint ? &snapshot : NULL;
    const char *status;
#if PC_LAZY_OBSERVER
    if (lazy) {
        if (allowance) {
#if PC_COMPARE_OBSERVER
#if PC_COMPARE_TAKES_DEPTH
            if (compare) answers = pc_fn_ask_compare_observe(&ctx, TB_INT(0), at_sort, subject, right);
#else
            if (compare) answers = pc_fn_ask_compare_observe(&ctx, at_sort, subject, right);
#endif
            else
#endif
            answers = pc_fn_ask_lazy_observe(&ctx, at_sort, subject, right);
        }
        if (ctx.S.exhausted || !answers.len) {
            tb_list_free(&answers);
            status = "pending";
        } else if (answers.len == 1) {
            status = "ready";
        } else {
            tb_list_free(&answers);
            observation_free(&observation);
            return literal_report("[\"refused\",\"the comparison returned competing continuations\"]", response, size);
        }
    } else
#endif
#if PC_HEAD_OBSERVER
    if (head) {
        if (allowance) answers = pc_fn_ask_head_observe(&ctx, at_sort, subject);
        if (ctx.S.exhausted || !answers.len) {
            tb_list_free(&answers);
            status = "pending";
        } else if (answers.len == 1) {
            status = "ended";
        } else {
            tb_list_free(&answers);
            observation_free(&observation);
            return literal_report("[\"refused\",\"the head observer returned competing ends\"]", response, size);
        }
    } else
#endif
#if PC_METERED
    if (ordered) {
        if (!query_ordered(&ctx, at_sort, subject, allowance, quota, &answers, &status, checkpoint)) {
            tb_list_free(&snapshot.replies);
            tb_list_free(&answers);
            observation_free(&observation);
            return 0;
        }
    } else
#endif
    {
        if (allowance) {
            TbTerm fuel = TB_NONE;
#if PC_METERED
            fuel = budgeted ? TB_INT(guest_allowance) : tb_sym_intern(&ctx.S, "PcUnlimited");
#endif
            answers = evaluate(&ctx, at_sort, subject, fuel);
        }
        status = ctx.S.exhausted || !allowance ? "pending" : "table-closed";
    }
    *response = NULL;
    *size = 0;
    FILE *out = open_memstream(response, size);
    bool complete = false;
    if (out) {
        if (record_roots) fputc('[', out);
        if (lazy) fprintf(out, "[%" PRIu64 ",%" PRIu64 ",", owner, revision);
        unsigned arity = head || lazy ? 2u : PC_METERED ? 4u : 2u;
        complete = write_report(out, &ctx.S, &answers, allowance, arity, budgeted, status, checkpoint);
        if (complete && lazy) fputc(']', out);
#ifdef PC_SCHEDULE_JOURNAL
        if (complete && record_roots) {
            fputc(',', out);
            complete = write_root_terms(out, &ctx.S, pc_schedule_journal, full_roots, callers);
            fputc(']', out);
        }
#endif
    }
    if (out && fclose(out)) complete = false;
    tb_list_free(&answers);
    tb_list_free(&snapshot.replies);
    tb_list_free(&snapshot.interrupted_replies);
    observation_free(&observation);
    if (!complete) {
        free(*response);
        *response = NULL;
        return 0;
    }
    return 1;
}

static const CettaSourceCompilerProviderV1 provider = {1u, "PrivateCallObservation", observe, free};

__attribute__((visibility("default")))
const CettaSourceCompilerProviderV1 *cetta_source_compiler_v1(void) { return &provider; }

#if PC_COMPARE_OBSERVER && PC_SCOPED_INPUT
#include "private_call_ranked.inc"
#endif
