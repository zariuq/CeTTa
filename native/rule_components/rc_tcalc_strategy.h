#ifndef RC_TCALC_STRATEGY_H
#define RC_TCALC_STRATEGY_H

#include "rc_tcalc_binder.h"

/* A selected comparison returns a relative proof. A caller supplies the
 * path and side at a use site, including when a memo shares the proof. */
enum {
    TB_STRATEGY_SEQUENCE,
    TB_STRATEGY_BETA, TB_STRATEGY_TYPE_BETA, TB_STRATEGY_UNFOLD,
    TB_STRATEGY_SIDE, TB_STRATEGY_FIELD, TB_STRATEGY_ETA, TB_STRATEGY_ARGUMENT,
    TB_STRATEGY_COMPARISON, TB_STRATEGY_HEAD_REDUCTION, TB_STRATEGY_SCOPE,
};

enum { TB_STRATEGY_PLAIN, TB_STRATEGY_TERM, TB_STRATEGY_TYPE };
#define TB_STRATEGY_UNAVAILABLE UINT32_MAX

typedef struct {
    uint32_t hash;
    uint8_t op, count;
    TbTerm args[4];
} TbStrategyNode;

/* Allocate evidence separately from term IDs. Request hashes and work
 * allowances then see the same terms with or without a receipt. */
typedef struct {
    TbStrategyNode *nodes;
    uint32_t count, capacity;
    uint32_t *index, index_capacity;
    TbMap depths;
} TbStrategyStore;

typedef struct {
    uint8_t slot, binder;
} TbStrategyField;

typedef struct {
    TbTerm proof, spine_prefix;
    const TbStrategyField *fields;
    unsigned field_count, next_field;
    unsigned eta_binder;
    bool eta_right;
} TbStrategyComparison;

typedef struct {
    TbTerm proof;
    bool exposed;
} TbStrategyAnswer;

static inline bool tb_strategy_grow_index(TbStrategyStore *s) {
    uint64_t cap = s->index_capacity ? (uint64_t)s->index_capacity * 2 : 64;
    if (cap > SIZE_MAX / sizeof(*s->index) || cap >= UINT32_MAX) return false;
    uint32_t *slots = calloc((size_t)cap, sizeof(*slots));
    if (!slots) return false;
    uint32_t mask = (uint32_t)cap - 1;
    for (uint32_t i = 0; i < s->count; ++i) {
        uint32_t offset = s->nodes[i].hash & mask;
        while (slots[offset]) offset = (offset + 1) & mask;
        slots[offset] = i + 1;
    }
    free(s->index);
    s->index = slots;
    s->index_capacity = (uint32_t)cap;
    return true;
}

static inline TbTerm tb_strategy_node(TbStrategyStore *s, uint8_t op, uint8_t count, const TbTerm *args) {
    if (count > 4 || s->count == UINT32_MAX - 1) return TB_STRATEGY_UNAVAILABLE;
    if ((op == TB_STRATEGY_BETA || op == TB_STRATEGY_TYPE_BETA || op == TB_STRATEGY_UNFOLD ||
         op == TB_STRATEGY_ARGUMENT) && (!count || !TB_IS_INT(args[0]))) return TB_STRATEGY_UNAVAILABLE;
    if ((uint64_t)(s->count + 1) * 2 > s->index_capacity && !tb_strategy_grow_index(s))
        return TB_STRATEGY_UNAVAILABLE;
    uint32_t hash = tb_hash_node(op, count, 0, 0, args);
    uint32_t mask = s->index_capacity - 1, offset = hash & mask;
    while (s->index[offset]) {
        uint32_t id = s->index[offset];
        const TbStrategyNode *node = &s->nodes[id - 1];
        if (node->hash == hash && node->op == op && node->count == count &&
            (!count || !memcmp(node->args, args, count * sizeof(*args)))) return id;
        offset = (offset + 1) & mask;
    }
    if (s->count == s->capacity) {
        uint64_t cap = s->capacity ? (uint64_t)s->capacity * 2 : 32;
        if (cap > SIZE_MAX / sizeof(*s->nodes) || cap >= UINT32_MAX) return TB_STRATEGY_UNAVAILABLE;
        TbStrategyNode *nodes = realloc(s->nodes, (size_t)cap * sizeof(*nodes));
        if (!nodes) return TB_STRATEGY_UNAVAILABLE;
        s->nodes = nodes;
        s->capacity = (uint32_t)cap;
    }
    TbStrategyNode *node = &s->nodes[s->count++];
    *node = (TbStrategyNode){.hash = hash, .op = op, .count = count};
    if (count) memcpy(node->args, args, count * sizeof(*args));
    s->index[offset] = s->count;
    return s->count;
}

static inline const TbStrategyNode *tb_strategy_get(const TbStrategyStore *s, TbTerm id) {
    return id && id <= s->count ? &s->nodes[id - 1] : NULL;
}

/* A receipt owns the order of its lexical declarations. Query contexts
 * can reset or canonicalize their assumptions without changing this scope. */
static inline TbTerm tb_strategy_scope(TbStrategyStore *s, TbTerm parent, TbTerm assumption) {
    return parent == TB_STRATEGY_UNAVAILABLE ? parent :
        tb_strategy_node(s, TB_STRATEGY_SCOPE, 2, (TbTerm[]){parent, assumption});
}

static inline void tb_strategy_free(TbStrategyStore *s) {
    tb_map_free(&s->depths);
    free(s->nodes);
    free(s->index);
    *s = (TbStrategyStore){0};
}

static inline void tb_strategy_append(TbStrategyStore *s, TbTerm *proof, TbTerm next) {
    if (!next) return;
    if (*proof == TB_STRATEGY_UNAVAILABLE || next == TB_STRATEGY_UNAVAILABLE) *proof = TB_STRATEGY_UNAVAILABLE;
    else *proof = *proof ? tb_strategy_node(s, TB_STRATEGY_SEQUENCE, 2, (TbTerm[]){*proof, next}) : next;
}

static inline TbTerm tb_strategy_depth(TbStrategyStore *proofs, const TbStore *s, TbTerm spine,
                                       TbTerm halt, const uint16_t *frames, size_t count) {
    TbTerm cursor = spine;
    uint32_t depth = 0;
    while (cursor != halt) {
        TbTerm known = tb_map_get(&proofs->depths, cursor);
        if (known) {
            if (TB_INT_VAL(known) > TB_IMM_PAY - depth) return TB_NONE;
            depth += TB_INT_VAL(known);
            break;
        }
        if (!TB_IS_NODE(cursor) || cursor >= s->nnodes || s->nodes[cursor].arity != 2 ||
            depth == TB_IMM_PAY) return TB_NONE;
        uint16_t tag = s->nodes[cursor].tag;
        size_t frame = 0;
        while (frame < count && tag != frames[frame]) ++frame;
        if (frame == count) return TB_NONE;
        cursor = tb_kid(s, cursor, 1);
        ++depth;
    }
    for (uint32_t remaining = depth; spine != cursor; --remaining) {
        tb_map_put(&proofs->depths, spine, TB_INT(remaining));
        spine = tb_kid(s, spine, 1);
    }
    return TB_INT(depth);
}

static inline void tb_strategy_head(TbStrategyStore *s, TbStrategyComparison *cmp, bool right, TbTerm head) {
    if (head) tb_strategy_append(s, &cmp->proof, tb_strategy_node(s, TB_STRATEGY_SIDE, 2,
                                                                 (TbTerm[]){TB_INT(right), head}));
}

static inline void tb_strategy_field(TbStrategyStore *s, TbStrategyComparison *cmp, TbTerm child) {
    if (cmp->eta_binder) {
        tb_strategy_append(s, &cmp->proof, tb_strategy_node(s, TB_STRATEGY_ETA, 3,
            (TbTerm[]){TB_INT(cmp->eta_right), TB_INT(cmp->eta_binder), child}));
        cmp->eta_binder = TB_STRATEGY_PLAIN;
    } else {
        if (cmp->next_field == cmp->field_count) {
            cmp->proof = TB_STRATEGY_UNAVAILABLE;
            return;
        }
        TbStrategyField field = cmp->fields[cmp->next_field++];
        if (child) tb_strategy_append(s, &cmp->proof, tb_strategy_node(s, TB_STRATEGY_FIELD, 3,
            (TbTerm[]){TB_INT(field.slot), TB_INT(field.binder), child}));
    }
}

static inline void tb_strategy_record(TbStrategyStore *s, TbReadCut *cut, uint8_t op,
                                      TbTerm left, TbTerm right, TbTerm scope, TbStrategyAnswer answer) {
    if (answer.exposed && tb_read_cut_retains_strategy(cut))
        tb_strategy_append(s, &cut->strategy_receipts,
            tb_strategy_node(s, op, 4, (TbTerm[]){left, right, scope, answer.proof}));
}

#endif
