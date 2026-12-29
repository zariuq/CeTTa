#include "tcalc_pool.h"
#include "tcalc_binder.h"
#include "tcalc_digits.h"
#include "tcalc_records.h"
#include "tcalc_term_memo.h"

#include <stdlib.h>
#include <string.h>

size_t tc_terms_live(const TcTerms *t) { return t->live; }
size_t tc_terms_extent(const TcTerms *t) { return tc_total_nodes(t); }
size_t tc_terms_size(const TcTerms *t) {
    return t->live * sizeof *t->node + t->items * sizeof *t->item + t->bytes + tc_digits_size(t);
}
uint64_t tc_terms_collections(const TcTerms *t) { return t->collections; }

static CettaMamRowKey spelling_owner(const void *store, uint32_t number) {
    return (CettaMamRowKey){0, ((const TcTerm *)store)[number-1], 0};
}

/* The linked list holds the most recent label first. Build the matching
 * queues of positions in reverse consumption order. A position is first a
 * link to the next position of its key, then an offset in the label list.
 * Missing entries use offset zero, distinct from a stored spelling of zero. */
static bool spelling_positions(const TcSpellingView *v, CettaMamRowIndex *pending) {
    CettaMamRowView rows = {v->atoms, spelling_owner};
    for (size_t j = 0; j < v->count; ++j) {
        size_t i = v->order == TC_SPELL_SOURCE ? j : v->count - 1 - j;
        uint32_t id = (uint32_t)i + 1;
        CettaMamRowKey key = spelling_owner(v->atoms, id);
        uint32_t *head = cetta_mam_row_slot(pending, rows, key);
        v->positions[i] = head ? *head : 0;
        if (head) {
            /* The run convention starts over on a separated repetition.
             * Such a view needs independent walks of the same label list. */
            if (v->order == TC_SPELL_RUNS && *head != id+1) return false;
            *head = id;
        } else if (!cetta_mam_row_insert(pending, rows, key, id, NULL)) return false;
    }
    const uint32_t *labels = v->terms->labels;
    for (uint32_t p = v->list; p && pending->used; p = labels[p]) {
        CettaMamRowKey key = {0, labels[p+1], 0};
        uint32_t *head = cetta_mam_row_slot(pending, rows, key);
        if (!head) continue;
        uint32_t id = *head, next = v->positions[id-1];
        if (next) *head = next;
        else if (!cetta_mam_row_move(pending, key, id, 0)) return false;
        v->positions[id-1] = p;
    }
    for (size_t b = 0; pending->used && b < pending->count; ++b) {
        const CettaMamBucket10 *bucket = &pending->buckets[b];
        for (uint8_t k = 0; k < bucket->count; ++k) {
            uint32_t id = bucket->slot[k];
            while (id) {
                uint32_t next = v->positions[id-1];
                v->positions[id-1] = 0;
                id = next;
            }
        }
    }
    return true;
}

TcSpellingView tc_spelling_view(const TcTerms *terms, TcSpelling list, const TcTerm *atoms,
                                size_t count, TcSpellingOrder order) {
    TcSpellingView v = {terms, atoms, count, list, order, NULL};
    if (!list || count < 32 || count > UINT32_MAX || count > SIZE_MAX / sizeof(*v.positions)) return v;
    v.positions = malloc(count * sizeof(*v.positions));
    if (!v.positions) return v;
    CettaMamRowIndex pending = {0};
    if (!spelling_positions(&v, &pending)) {
        free(v.positions);
        v.positions = NULL;
    }
    cetta_mam_row_release(&pending);
    return v;
}

TcSpelling tc_spelling_at(const TcSpellingView *v, size_t i) {
    TcTerm atom = v->atoms[i];
    TcSpelling fallback = tc_spelling(v->terms, atom);
    if (!v->list || (v->order == TC_SPELL_SOURCE && !tc_has_binding(v->terms, atom))) return fallback;
    if (v->positions) {
        uint32_t p = v->positions[i];
        return p ? v->terms->labels[p+2] : fallback;
    }
    uint32_t copy = 0;
    if (v->order == TC_SPELL_SOURCE) {
        for (size_t j = i+1; j < v->count; ++j) copy += v->atoms[j] == atom;
    } else {
        for (size_t j = i; j && v->atoms[j-1] == atom; --j) ++copy;
    }
    return tc_spell_get(v->terms, v->list, atom, copy, fallback);
}

void tc_spelling_close(TcSpellingView *v) {
    free(v->positions);
    *v = (TcSpellingView){0};
}

/* The ids of both expression vertices and spelling vertices are local
 * to a pool. Copy each graph in postorder. Two occurrences of the same
 * expression can have different spelling vertices. Neither traversal
 * needs to print a name, open a binder or follow the C stack. */
typedef struct { uint32_t id, next; } TransferFrame;
typedef struct {
    TcTermMemo translated;
    TransferFrame *stack;
    size_t capacity;
    uint32_t *items;
    size_t width;
} TransferWalk;

struct TcTransfer {
    const TcTerms *from;
    TcTerms *to;
    uint64_t source_epoch, target_epoch;
    TransferWalk values, spellings;
    bool (*reserve)(void *, uint64_t);
    void *context;
};

void tc_transfer_meter(TcTransfer *copy, bool (*reserve)(void *, uint64_t), void *context) {
    if (!copy) return;
    copy->reserve = reserve;
    copy->context = context;
}

TcTransfer *tc_transfer_open(const TcTerms *from, TcTerms *to) {
    if (!tc_has_item_offsets(from) || !tc_has_item_offsets(to) || from == to ||
        from->failed || to->failed || from->digits || to->digits ||
        from->integer_marks || to->integer_marks) return NULL;
    TcTransfer *copy = calloc(1, sizeof(*copy));
    if (copy) {
        copy->from = from;
        copy->to = to;
        copy->source_epoch = from->collections;
        copy->target_epoch = to->collections;
    }
    return copy;
}

static void transfer_walk_free(TransferWalk *walk) {
    free(walk->translated.slots);
    free(walk->stack);
    free(walk->items);
}

void tc_transfer_close(TcTransfer *copy) {
    if (!copy) return;
    transfer_walk_free(&copy->values);
    transfer_walk_free(&copy->spellings);
    free(copy);
}

static bool transfer_push(TransferWalk *walk, size_t depth, uint32_t id) {
    if (depth == walk->capacity) {
        if (depth > SIZE_MAX / 2 / sizeof(*walk->stack)) return false;
        size_t room = depth ? depth * 2 : 16;
        TransferFrame *stack = realloc(walk->stack, room * sizeof(*stack));
        if (!stack) return false;
        walk->stack = stack;
        walk->capacity = room;
    }
    walk->stack[depth] = (TransferFrame){id, 0};
    return true;
}

static TcTerm transfer_value(TcTransfer *copy, TcTerm term, const TcTerm *items) {
    const TcTerms *from = copy->from;
    TcTerms *to = copy->to;
    size_t length;
    const char *bytes;
    switch (tc_kind(from, term)) {
    case TC_EXPRESSION: return tc_expression(to, items, tc_length(from, term));
    case TC_LOCAL: return tc_local(to, tc_index(from, term));
    /* The transfer memo shares one new identity per source name. */
    case TC_ISSUED: return tc_issue_name(to, &to->issued);
    case TC_UNKNOWN: return tc_unknown(to, tc_index(from, term));
    case TC_BINDING: return tc_binding(to, tc_value(from, term));
    case TC_INTEGER: return tc_integer(to, tc_value(from, term));
    case TC_SYMBOL:
        bytes = tc_bytes(from, term, &length);
        return tc_symbol(to, bytes, length);
    case TC_STRING:
        bytes = tc_bytes(from, term, &length);
        return tc_string(to, bytes, length);
    case TC_BIG_INTEGER:
        bytes = tc_bytes(from, term, &length);
        return tc_number(to, bytes, length);
    }
    return 0;
}

static uint32_t transfer_graph(TcTransfer *copy, uint32_t root, bool spelling) {
    if (!copy || !root) return 0;
    const TcTerms *from = copy->from;
    if (from->collections != copy->source_epoch || copy->to->collections != copy->target_epoch ||
        from->failed || copy->to->failed) return 0;
    TransferWalk *walk = spelling ? &copy->spellings : &copy->values;
    uint32_t known = tc_memo_get(&walk->translated, root);
    if (known) return known;
    if (!transfer_push(walk, 0, root)) return 0;
    size_t depth = 1;
    while (depth) {
        TransferFrame *frame = &walk->stack[depth-1];
        uint32_t id = frame->id;
        size_t width;
        const uint32_t *children = NULL;
        if (spelling) {
            if (id >= from->labels_len || from->labels_len - id < 2) return 0;
            width = from->labels[id];
            if (width > from->labels_len - id - 2) return 0;
            children = from->labels + id + 2;
        } else {
            if (id >= from->nodes || from->node[id].kind == TC_RECYCLED_NODE) return 0;
            width = tc_length(from, id);
            if (width) children = from->item + from->node[id].start;
        }
        if (!frame->next && copy->reserve) {
            uint64_t units = 1u + (uint64_t)width;
            if (!spelling) {
                TcKind kind = tc_kind(from, id);
                if (kind == TC_SYMBOL || kind == TC_STRING || kind == TC_BIG_INTEGER)
                    units += from->node[id].length / 64;
            }
            if (!copy->reserve(copy->context, units)) return 0;
        }
        if (frame->next < width) {
            uint32_t child = children[frame->next++];
            if (!child && !spelling) return 0;
            if (spelling && child >= id) return 0;
            if (child && !tc_memo_get(&walk->translated, child)) {
                if (!transfer_push(walk, depth, child)) return 0;
                ++depth;
            }
            continue;
        }
        if (width > walk->width) {
            if (width > SIZE_MAX / sizeof(*walk->items)) return 0;
            uint32_t *items = realloc(walk->items, width * sizeof(*items));
            if (!items) return 0;
            walk->width = width;
            walk->items = items;
        }
        for (size_t i = 0; i < width; ++i) {
            walk->items[i] = tc_memo_get(&walk->translated, children[i]);
            if (children[i] && !walk->items[i]) return 0;
        }
        uint32_t result;
        if (spelling) {
            uint32_t name = from->labels[id + 1];
            if (name >= from->labels_len) return 0;
            const char *label = name ? (const char *)(from->labels + name) : NULL;
            size_t bytes = 0;
            if (label && !copy->reserve) bytes = strlen(label);
            else if (label) while (label[bytes]) {
                ++bytes;
                if (!(bytes % 64) && !copy->reserve(copy->context, 1)) return 0;
            }
            result = tc_spell(copy->to, 0, label, bytes, walk->items, (uint32_t)width);
        } else {
            const TcTerm empty = 0;
            result = transfer_value(copy, id, width ? walk->items : &empty);
            if (!result || tc_kind(copy->to, result) != tc_kind(from, id)) return 0;
            TcSpelling original = tc_spelling(from, id);
            if (original) {
                TcSpelling mapped = transfer_graph(copy, original, true);
                if (!mapped) return 0;
                tc_remember_spelling(copy->to, result, mapped);
            }
        }
        if (!result || copy->to->failed || !tc_memo_put(&walk->translated, id, result)) return 0;
        --depth;
    }
    return tc_memo_get(&walk->translated, root);
}

TcTerm tc_transfer_term(TcTransfer *copy, TcTerm term) {
    return transfer_graph(copy, term, false);
}

TcSpelling tc_transfer_spelling(TcTransfer *copy, TcSpelling tree) {
    return transfer_graph(copy, tree, true);
}

/* Each group is built during a single enumeration. A child either
 * refers to a permanently retained handle or to an earlier expression
 * in that group's postorder. The low 31 bits hold a handle or offset. */
#define STORED_NODE (UINT32_C(1) << 31)
enum { STORED_WIDTH = 8 };

typedef struct StoredGroup StoredGroup;
struct TcStoredTerm {
    const StoredGroup *group;
    uint32_t root;
    const TcStoredTerm **destination;
};

struct StoredGroup {
    const TcRootPrefix *owner;
    StoredGroup *older;
    TcStoredTerm *roots;
    size_t count, capacity;
    uint32_t *words;
    size_t used, room;
};

typedef struct {
    uint32_t source, count;
    uint32_t items[STORED_WIDTH];
} StoredFrame;

typedef struct {
    StoredFrame *frames;
    size_t capacity;
    TcTermMemo translated;
} StoreWalk;

static void finish_walk(StoreWalk *w) {
    free(w->frames);
    free(w->translated.slots);
}

static void free_groups(StoredGroup *p) {
    while (p) {
        StoredGroup *next = p->older;
        free(p->roots);
        free(p->words);
        free(p);
        p = next;
    }
}

struct TcRetainer {
    TcRootPrefix *prefix;
    StoredGroup *group;
    StoreWalk walk;
    const TcTerms *terms;
    uint8_t *bits;
    size_t base;
    TcTermMemo reused_map; /* 1 = unmarked new reused id (< base); 2 = marked new reused id */
    TcTerm *stack;
    size_t pending, capacity;
    size_t nitem, nbyte, alive, digits; /* so many parts, bytes, terms, and bytes for the digits of numbers */
};

/* A term is immutable while its identifier is live. A successful
 * collection preserves its marked closure. The collection number
 * prevents reuse of an old mark after an identifier is recycled. */
struct TcRootPrefix {
    StoredGroup *groups;
    const TcTerms *terms;
    uint64_t collection;
    uint8_t *bits;
    size_t extent, nitem, nbyte, alive, stored;
    size_t pinned;
};

size_t tc_stored_count(const TcRootPrefix *prefix) {
    return prefix ? prefix->stored : 0;
}

void tc_root_prefix_free(TcRootPrefix *prefix) {
    if (!prefix) return;
    free_groups(prefix->groups);
    free(prefix->bits);
    free(prefix);
}

static inline bool marked(const TcRetainer *r, size_t id) {
    if (id < r->base) {
        if (!r->reused_map.used) return true;
        TcTerm state = tc_memo_get(&r->reused_map, id);
        return state != 1;
    }
    size_t off = id - r->base;
    return (r->bits[off >> 3] & (1u << (off & 7))) != 0;
}

/* Constructor identities are weak references. A recycled ID can denote
 * ordinary data on the very next insertion. */
static void forget_discarded_heads(TcTerms *t, const TcRetainer *r) {
    TcTerm *heads[] = {&t->clauses_head, &t->rest_head, &t->await_head, &t->whenever_head, &t->scope_head,
                       &t->quote_head, &t->drop_head, &t->rewrite_label, &t->rewrite_head};
    for (size_t i = 0; i < sizeof heads / sizeof *heads; ++i)
        if (*heads[i] && !marked(r, *heads[i])) *heads[i] = 0;
}

static inline void set_bit(TcRetainer *r, size_t id) {
    size_t off = id - r->base;
    r->bits[off >> 3] |= (uint8_t)(1u << (off & 7));
}

/* Called for every child, including duplicate roots already marked.
 * Keep the common early returns in the traversal loop. */
static inline __attribute__((always_inline)) bool mark(TcRetainer *r, TcTerm id) {
    const TcTerms *t = r->terms;
    if (!id || id >= t->nodes) return false;
    const TcNode *node = t->node + id;
    if (node->kind == TC_RECYCLED_NODE) return false;
    if (id < r->base) {
        if (!r->reused_map.used) return true;
        TcTerm state = tc_memo_get(&r->reused_map, id);
        if (state != 1) return true;
        tc_memo_replace(&r->reused_map, id, 2);
    } else {
        size_t off = id - r->base;
        uint8_t bit = (uint8_t)(1u << (off & 7));
        if (r->bits[off >> 3] & bit) return true;
        r->bits[off >> 3] |= bit;
    }
    ++r->alive;
    if (node->kind != TC_EXPRESSION) {
        if (tc_kind_has_bytes((TcKind)node->kind)) r->nbyte += node->length;
        return true;
    }
    if (!node->length) return true;
    if (!(node->head & TC_INLINE_FLAG)) r->nitem += node->length;
    if ((node->ground & TC_NODE_NUMBER) != 0) r->digits += tc_digits_of(t, id);
    if (r->pending == r->capacity) {
        if (r->capacity > SIZE_MAX / 2 / sizeof *r->stack) return false;
        size_t n = r->capacity ? 2 * r->capacity : 64;
        TcTerm *p = realloc(r->stack, n * sizeof *p);
        if (!p) return false;
        r->stack = p;
        r->capacity = n;
    }
    r->stack[r->pending++] = id;
    return true;
}

/* Remove one entry from the open-addressed interning table using wrap-around
 * backward-shift deletion. No-op when the term was anchor-indexed instead. */
static void slot_remove(TcTerms *t, uint32_t hash, TcTerm id) {
    size_t mask = t->slots - 1;
    size_t hole = hash & mask;
    uint64_t target = ((uint64_t)hash << 32) | id;
    while (t->slot[hole] && t->slot[hole] != target) hole = (hole + 1) & mask;
    if (!t->slot[hole]) return;
    t->slot[hole] = 0;
    --t->indexed;
    for (size_t i = (hole + 1) & mask; t->slot[i]; i = (i + 1) & mask) {
        size_t home = (size_t)(t->slot[i] >> 32) & mask;
        if (((i - home) & mask) < ((i - hole) & mask)) continue;
        t->slot[hole] = t->slot[i];
        t->slot[i] = 0;
        hole = i;
    }
}

static inline uint32_t dead_node_hash(const TcTerms *t, const TcNode *node) {
    if (node->kind != TC_EXPRESSION) return node->hash;
    if (node->head & TC_INLINE_FLAG) {
        TcTerm buf[3] = {tc_expression_label(node->value),
                         node->start & ~TC_INLINE_HEAD_SYM,
                         node->head & ~TC_INLINE_FLAG};
        return node->length ? tc_items_hash(buf, node->length) : 0;
    }
    return node->length ? tc_items_hash(t->item + node->start, node->length) : 0;
}

static inline uint32_t tc_primary_hash_items(const TcTerms *t, TcTerm id, const uint32_t *items) {
    const TcNode *node = t->node + id;
    if (node->kind != TC_EXPRESSION || (node->ground & TC_NODE_NUMBER) != 0) return node->hash;
    if (!node->loose && !(node->binder_flags & TC_INFO_RANGE_HIGH)) return node->hash;
    if (node->head & TC_INLINE_FLAG) {
        TcTerm buf[3] = {tc_expression_label(node->value),
                         node->start & ~TC_INLINE_HEAD_SYM,
                         node->head & ~TC_INLINE_FLAG};
        return node->length ? tc_items_hash(buf, node->length) : 0;
    }
    return node->length ? tc_items_hash(items + node->start, node->length) : 0;
}

static inline void unindex_dead_node(TcTerms *t, TcTerm id) {
    if (t->compact_index) {
        if (cetta_mam_b10_remove(t->buckets, t->bucket_count, dead_node_hash(t, t->node + id), id)) {
            --t->indexed;
            t->compact_deletes = cetta_mam_b10_credit_add(t->compact_deletes, t->bucket_count, 1u);
        }
        return;
    }
    slot_remove(t, dead_node_hash(t, t->node + id), id);
}

/* Finish each root immediately. For roots in dependency order the
 * stack rarely contains more than the current expression. A number
 * does not need its half, which can be made again. */
bool tc_retain_term(TcRetainer *r, TcTerm root) {
    if (!mark(r, root)) return false;
    const TcTerms *t = r->terms;
    while (r->pending) {
        const TcNode *node = t->node + r->stack[--r->pending];
        if (node->head & TC_INLINE_FLAG) {
            for (uint32_t i = 0; i < node->length; ++i) {
                uint32_t item = tc_node_item_inline(node, i);
                if (item < TC_HALF && !mark(r, item)) return false;
            }
        } else {
            for (uint32_t i = 0; i < node->length; ++i) {
                uint32_t item = t->item[node->start + i];
                if (item < TC_HALF && !mark(r, item)) return false;
            }
        }
    }
    return true;
}

static void *more_room(void *p, size_t *capacity, size_t n, size_t width) {
    if (*capacity >= n) return p;
    size_t cap = *capacity ? *capacity : 16;
    while (cap < n) {
        if (cap > SIZE_MAX / 2) return NULL;
        cap *= 2;
    }
    if (cap > SIZE_MAX / width) return NULL;
    void *next = realloc(p, cap * width);
    if (next) *capacity = cap;
    return next;
}

/* Return an immutable reference. An expression too wide for a frame
 * stays in the ordinary retained set, with all its children. The
 * memo spans every root in the group. No reader can observe it. */
static uint32_t store_root(TcRetainer *r, TcTerm term) {
    const TcTerms *t = r->terms;
    StoredGroup *group = r->group;
    StoreWalk *w = &r->walk;
    size_t depth = 0;
    for (;;) {
        uint32_t value = term;
        if (!marked(r, term)) {
            const TcNode *node = t->node + term;
            if (node->kind != TC_EXPRESSION || !node->length || (node->ground & TC_NODE_NUMBER) != 0 ||
                node->length > STORED_WIDTH || group->used >= STORED_NODE) {
                if (!tc_retain_term(r, term)) return 0;
            } else {
                value = tc_memo_get(&w->translated, term);
                if (!value) {
                    StoredFrame *frames = more_room(w->frames, &w->capacity, depth+1, sizeof *frames);
                    if (!frames) return 0;
                    w->frames = frames;
                    StoredFrame *frame = frames + depth++;
                    frame->source = term;
                    frame->count = 0;
                    term = (node->head & TC_INLINE_FLAG) ? tc_expression_label(node->value) : t->item[node->start];
                    continue;
                }
            }
        }
        for (;;) {
            if (!depth) return value;
            StoredFrame *frame = w->frames + depth - 1;
            const TcNode *node = t->node + frame->source;
            frame->items[frame->count++] = value;
            if (frame->count < node->length) {
                term = (node->head & TC_INLINE_FLAG) ? tc_node_item_inline(node, frame->count) : t->item[node->start + frame->count];
                break;
            }
            --depth;
            if (group->used >= STORED_NODE) {
                if (!tc_retain_term(r, frame->source)) return 0;
                value = frame->source;
                continue;
            }
            size_t end = group->used + node->length + 1;
            uint32_t *words = more_room(group->words, &group->room, end, sizeof *words);
            if (!words) return 0;
            group->words = words;
            value = STORED_NODE | (uint32_t)group->used;
            words[group->used] = node->length;
            memcpy(words + group->used+1, frame->items, node->length * sizeof *words);
            group->used = end;
            if (!tc_memo_put(&w->translated, frame->source, value)) return 0;
        }
    }
}

bool tc_retain_stored(TcRetainer *r, TcTerm term, const TcStoredTerm **destination) {
    if (!r->prefix || !destination || *destination || !term || term >= r->terms->nodes) return false;
    if (marked(r, term)) return true;
    if (r->terms->nodes > STORED_NODE) return tc_retain_term(r, term);
    if (!r->group && !(r->group = calloc(1, sizeof *r->group))) return false;
    StoredGroup *group = r->group;
    uint32_t root = store_root(r, term);
    if (!(root & STORED_NODE)) return root != 0;
    TcStoredTerm *roots = more_room(group->roots, &group->capacity, group->count+1, sizeof *roots);
    if (!roots) return false;
    group->roots = roots;
    roots[group->count++] = (TcStoredTerm){group, root, destination};
    return true;
}

/* Publish after the last operation that can fail. The immutable group
 * and its roots share the lifetime of the prefix. */
static void publish_stored(TcRootPrefix *prefix, StoredGroup *group) {
    if (!group) return;
    group->owner = prefix;
    group->older = prefix->groups;
    prefix->groups = group;
    for (size_t j = 0; j < group->count; ++j) {
        TcStoredTerm *root = group->roots + j;
        *root->destination = root;
        root->destination = NULL;
    }
}

/* Read only the part reachable from one requested root. Every expression
 * is interned with the original ordered children, including binding forms.
 * The temporary map is local to this reconstruction. */
static TcTerm restore_root(TcTerms *t, const TcStoredTerm *root, StoreWalk *w) {
    const StoredGroup *group = root->group;
    const TcRootPrefix *prefix = group->owner;
    const TcTerms *home = t->base ? (const TcTerms *)t->base : t;
    if (home != prefix->terms || home->collections != prefix->collection) return 0;
    size_t depth = 0;
    uint32_t ref = root->root;
    for (;;) {
        TcTerm value;
        if (!(ref & STORED_NODE)) {
            if (!ref || ref >= prefix->extent || !(prefix->bits[ref >> 3] & (1u << (ref & 7)))) return 0;
            value = ref;
        } else {
            uint32_t pos = ref & ~STORED_NODE;
            if (pos >= group->used || (depth && pos >= w->frames[depth-1].source)) return 0;
            value = tc_memo_get(&w->translated, pos);
            if (!value) {
                uint32_t n = group->words[pos];
                if (!n || n > STORED_WIDTH || n >= group->used - pos) return 0;
                StoredFrame *frames = more_room(w->frames, &w->capacity, depth+1, sizeof *frames);
                if (!frames) return 0;
                w->frames = frames;
                StoredFrame *frame = frames + depth++;
                frame->source = pos;
                frame->count = 0;
                ref = group->words[pos+1];
                continue;
            }
        }
        for (;;) {
            if (!depth) return value;
            StoredFrame *frame = w->frames + depth - 1;
            uint32_t pos = frame->source;
            frame->items[frame->count++] = value;
            if (frame->count < group->words[pos]) {
                ref = group->words[pos + frame->count + 1];
                break;
            }
            --depth;
            value = tc_expression(t, frame->items, frame->count);
            if (!value || !tc_memo_put(&w->translated, pos, value)) return 0;
        }
    }
}

TcTerm tc_stored_term(TcTerms *t, const TcStoredTerm *root) {
    if (!t || !root) return 0;
    StoreWalk w = {0};
    TcTerm answer = restore_root(t, root, &w);
    finish_walk(&w);
    return answer;
}

/* The numbers before this place that are marked at the beginning count with their digits, which newer ones can share. */
static void count_digits(TcRetainer *r, TcTerms *t, size_t before) {
    tc_digits_begin_count(t);
    for (size_t i = 1; t->digits && i < before; ++i)
        if (marked(r, i) && (t->node[i].ground & TC_NODE_NUMBER) != 0) r->digits += tc_digits_of(t, (TcTerm)i);
}

size_t tc_retained_size(const TcRetainer *r) {
    return r->alive * sizeof *r->terms->node + r->nitem * sizeof *r->terms->item + r->nbyte + r->digits;
}

typedef struct { const TcTerm *data; size_t count; } RootArray;

static bool enumerate_array(TcRetainer *r, const void *context) {
    const RootArray *a = context;
    for (size_t i = 0; i < a->count; ++i)
        if (!tc_retain_term(r, a->data[i])) return false;
    return true;
}

bool tc_terms_collect(TcTerms *t, size_t pinned, const TcTerm *roots, size_t count) {
    return (!count || roots) &&
        tc_terms_collect_from(t, pinned, enumerate_array, &(RootArray){roots, count});
}

static bool collect(TcTerms *t, size_t pinned, TcEnumerateRoots enumerate,
                    const void *context, TcRootPrefix *prefix) {
    if (t->failed || t->base_nodes || pinned > t->nodes || !enumerate) return false;
    TcRetainer r = {.prefix=prefix, .terms=t, .bits=calloc((t->nodes >> 3) + 1, 1)};
    if (!r.bits) return false;
    bool append = prefix && prefix->bits;
    size_t prev_extent = append ? prefix->extent : 0;
    if (append) {
        if (prefix->terms != t || prefix->collection != t->collections ||
            prefix->extent > t->nodes) {
            free(r.bits);
            return false;
        }
        memcpy(r.bits, prefix->bits, (prefix->extent >> 3) + 1);
        r.nitem = prefix->nitem;
        r.nbyte = prefix->nbyte;
        r.alive = prefix->alive;
    }
    if (t->digits) count_digits(&r, t, prev_extent);
    uint32_t *items = NULL;
    uint64_t *table = NULL;
    CettaMamBucket10 *new_buckets = NULL;
    TcTermMemo extra_skip = {0};
    char *bytes = NULL;
    bool ok = false;
    /* A reused low id can contain a child above the current pin boundary. */
    if (append && pinned <= prefix->pinned && t->track_new && !t->reused_overflow) {
        for (size_t k = 0; k < t->reused_len; ++k) {
            TcTerm id = t->reused[k];
            if (id && id < pinned && t->node[id].kind != TC_RECYCLED_NODE &&
                !tc_retain_term(&r, id)) goto done;
        }
    } else {
        for (size_t i = 1; i < pinned; ++i)
            if (t->node[i].kind != TC_RECYCLED_NODE && !tc_retain_term(&r, (TcTerm)i)) goto done;
    }
    TcTerm digit[3];
    for (int i = 0; tc_digits_constructors(t, digit) && i < 3; ++i)
        if (!tc_retain_term(&r, digit[i])) goto done;
    if (!enumerate(&r, context)) goto done;
    if (r.group && r.group->room > r.group->used && r.group->used) {
        uint32_t *smaller = realloc(r.group->words, r.group->used * sizeof *smaller);
        if (smaller) {
            r.group->words = smaller;
            r.group->room = r.group->used;
        }
    }
    free(r.stack);
    r.stack = NULL;

    size_t extent = t->nodes;
    while (extent > 1 && extent > pinned && !marked(&r, extent - 1)) --extent;
    size_t nitem = r.nitem, nbyte = r.nbyte, alive = r.alive;
    if (nitem > UINT32_MAX || nbyte > UINT32_MAX) goto done;
    /* The previous collection left the retained data in contiguous
     * prefixes. Newly allocated records append to them, including those
     * that use a recycled identifier. Only the suffix needs packing. */
    size_t dead_count = t->live - alive;
    bool fast_unindex;
    size_t slots = t->slots;
    size_t target_buckets = t->bucket_count;
    if (t->compact_index) {
        fast_unindex = append && !t->extra_indexed && !t->digits &&
                       !cetta_mam_b10_needs_repack(
                           t->bucket_count, t->bucket_overflows,
                           cetta_mam_b10_credit_add(t->compact_deletes, t->bucket_count, dead_count)) &&
                       dead_count <= t->bucket_count / 6u &&
                       (t->bucket_count <= CETTA_MAM_B10_INIT_BUCKETS ||
                        (t->indexed > dead_count && (t->indexed - dead_count) * 2u >= t->bucket_count * 3u));
        if (!fast_unindex) {
            size_t indexed = 0;
            for (size_t bi = 0; bi < t->bucket_count; ++bi) {
                const CettaMamBucket10 *b = t->buckets + bi;
                for (uint8_t s = 0; s < b->count; ++s)
                    if (marked(&r, b->slot[s])) ++indexed;
            }
            target_buckets = cetta_mam_b10_buckets_for(indexed);
        }
    } else {
        fast_unindex = append && !t->extra_indexed && !t->digits &&
                       dead_count <= t->slots / 64 &&
                       (t->slots <= 1024 ||
                        (t->indexed > dead_count && (t->indexed - dead_count) * 8 >= t->slots));
        if (!fast_unindex) {
            size_t indexed = 0;
            for (size_t j = 0; j < t->slots; ++j)
                if (t->slot[j] && marked(&r, (TcTerm)t->slot[j])) ++indexed;
            slots = 1024;
            while ((indexed + 2) * 2 > slots) slots *= 2;
        }
    }
    /* Zero-death monotone prefix identity path: every term created since the
     * previous collection survived at its existing item/byte offsets and no
     * weak parent or hash entry died. Commit the extended prefix in O(1). */
    if (append && dead_count == 0 && !r.group && fast_unindex &&
        extent == t->nodes && nitem == t->items && nbyte == t->bytes && !t->digits) {
        t->dirty_anchors = 0;
        t->dirty_anchor_overflow = false;
        t->reused_len = 0;
        t->reused_overflow = false;
        t->decided_len = 0;
        if (t->seen_cap && t->walk) memset(t->seen, 0, t->seen_cap * sizeof *t->seen);
        t->walk = 0;
        ++t->collections;
        t->last_collect_preserved_prefix = true;
        t->last_collect_has_prefix = true;
        t->track_new = true;
        t->track_anchor_limit = (uint32_t)extent;
        t->track_reused_limit = (uint32_t)extent;
        free(prefix->bits);
        size_t next_pinned = pinned > prefix->pinned ? pinned : prefix->pinned;
        *prefix = (TcRootPrefix){prefix->groups, t, t->collections, r.bits, extent,
                                 nitem, nbyte, alive, prefix->stored, next_pinned};
        r.bits = NULL;
        for (TcTermReader *reader = t->readers; reader; reader = reader->next) reader->collected(reader);
        ok = true;
        goto done;
    }
    size_t ii = append ? prefix->nitem : 0, bb = append ? prefix->nbyte : 0;
    size_t ni = nitem - ii, nb = nbyte - bb;
    size_t icap = ni < 8 ? 8 : ni + ni / 4;
    size_t bcap = nb < 8 ? 8 : nb + nb / 4;
    items = (!append || ni) ? malloc(icap * sizeof *items) : NULL;
    bytes = (!append || nb) ? malloc(bcap) : NULL;
    if (!fast_unindex) {
        if (t->compact_index) {
            new_buckets = calloc(target_buckets, sizeof *new_buckets);
            for (size_t k = 0; new_buckets && k < t->extra_keys_len; ++k) {
                TcTerm eid = t->extra_keys[k].id;
                if (!marked(&r, eid)) continue;
                TcTerm prev = tc_memo_get(&extra_skip, eid);
                if (!tc_memo_put(&extra_skip, eid, prev + 1u)) {
                    free(new_buckets);
                    new_buckets = NULL;
                    break;
                }
            }
        } else {
            table = calloc(slots, sizeof *table);
        }
    }
    if (((!append || ni) && !items) || ((!append || nb) && !bytes) ||
        (!fast_unindex && (t->compact_index ? !new_buckets : !table))) goto done;

    bool inc_sweep = append && t->track_new && !t->reused_overflow &&
                     !t->digits && !t->extra_indexed && extent >= prev_extent && prev_extent >= 1;
    if (inc_sweep) {
        for (size_t i = extent; i < t->nodes; ++i) {
            if (t->node[i].kind != TC_RECYCLED_NODE) {
                if (fast_unindex) unindex_dead_node(t, (TcTerm)i);
                if (i < t->spelling_cap) t->spelling[i] = 0;
            }
        }
        size_t ipos = 0, bpos = 0;
        for (size_t i = extent; i-- > prev_extent;) {
            TcNode *node = t->node + i;
            if (!marked(&r, i)) {
                if (node->kind != TC_RECYCLED_NODE) {
                    if (fast_unindex) unindex_dead_node(t, (TcTerm)i);
                    *node = (TcNode){.kind = TC_RECYCLED_NODE, .start = t->recycled};
                    t->recycled = (TcTerm)i;
                    if (!t->recycled_min || (TcTerm)i < t->recycled_min) t->recycled_min = (TcTerm)i;
                    if ((TcTerm)i > t->recycled_max) t->recycled_max = (TcTerm)i;
                    if (i < t->spelling_cap) t->spelling[i] = 0;
                }
                continue;
            }
            if (node->kind == TC_EXPRESSION && (TcTerm)node->value) {
                TcTerm raw = (TcTerm)node->value;
                TcTerm parent = raw & ~TC_PARENT_HAS_SLOT;
                if (parent == (TcTerm)i || parent >= extent || !marked(&r, parent)) {
                    TcTerm next_p = (raw & TC_PARENT_HAS_SLOT)
                        ? ((TcTerm)i | TC_PARENT_HAS_SLOT)
                        : ((t->extra_indexed || t->digits) ? (TcTerm)i : 0u);
                    if (next_p != raw)
                        node->value = tc_expression_word(tc_expression_label(node->value), next_p);
                }
            }
            if (node->kind == TC_EXPRESSION) {
                if (!(node->head & TC_INLINE_FLAG)) {
                    if (node->length) memcpy(items + ipos, t->item + node->start, (size_t)node->length * sizeof *items);
                    node->start = (uint32_t)(ii + ipos);
                    ipos += node->length;
                }
            } else if (tc_kind_has_bytes((TcKind)node->kind)) {
                if (node->length) memcpy(bytes + bpos, t->byte + node->start, node->length);
                node->start = (uint32_t)(bb + bpos);
                bpos += node->length;
            }
        }
        for (size_t k = 0; k < t->reused_len; ++k) {
            TcTerm id = t->reused[k];
            if (!id || id >= prev_extent) continue;
            TcNode *node = t->node + id;
            if (!marked(&r, id)) {
                if (node->kind != TC_RECYCLED_NODE) {
                    if (fast_unindex) unindex_dead_node(t, id);
                    *node = (TcNode){.kind = TC_RECYCLED_NODE, .start = t->recycled};
                    t->recycled = id;
                    if (!t->recycled_min || id < t->recycled_min) t->recycled_min = id;
                    if (id > t->recycled_max) t->recycled_max = id;
                    if (id < t->spelling_cap) t->spelling[id] = 0;
                }
                continue;
            }
            if (node->kind == TC_EXPRESSION && (TcTerm)node->value) {
                TcTerm raw = (TcTerm)node->value;
                TcTerm parent = raw & ~TC_PARENT_HAS_SLOT;
                if (parent == id || parent >= extent || !marked(&r, parent)) {
                    TcTerm next_p = (raw & TC_PARENT_HAS_SLOT)
                        ? (id | TC_PARENT_HAS_SLOT)
                        : ((t->extra_indexed || t->digits) ? id : 0u);
                    if (next_p != raw)
                        node->value = tc_expression_word(tc_expression_label(node->value), next_p);
                }
            }
            if (node->kind == TC_EXPRESSION) {
                if (!(node->head & TC_INLINE_FLAG)) {
                    if (node->length) memcpy(items + ipos, t->item + node->start, (size_t)node->length * sizeof *items);
                    node->start = (uint32_t)(ii + ipos);
                    ipos += node->length;
                }
            } else if (tc_kind_has_bytes((TcKind)node->kind)) {
                if (node->length) memcpy(bytes + bpos, t->byte + node->start, node->length);
                node->start = (uint32_t)(bb + bpos);
                bpos += node->length;
            }
        }
        if (!t->dirty_anchor_overflow) {
            for (size_t k = 0; k < t->dirty_anchors; ++k) {
                TcTerm a = t->dirty_anchor[k];
                if (!a || a >= prev_extent || !marked(&r, a)) continue;
                TcNode *node = t->node + a;
                if (node->kind == TC_EXPRESSION && (TcTerm)node->value) {
                    TcTerm raw = (TcTerm)node->value;
                    TcTerm parent = raw & ~TC_PARENT_HAS_SLOT;
                    if (parent == a || parent >= extent || !marked(&r, parent)) {
                        TcTerm next_p = (raw & TC_PARENT_HAS_SLOT)
                            ? (a | TC_PARENT_HAS_SLOT)
                            : ((t->extra_indexed || t->digits) ? a : 0u);
                        if (next_p != raw)
                            node->value = tc_expression_word(tc_expression_label(node->value), next_p);
                    }
                }
            }
        } else {
            for (size_t i = 1; i < prev_extent; ++i) {
                if (!marked(&r, i)) continue;
                TcNode *node = t->node + i;
                if (node->kind == TC_EXPRESSION && (TcTerm)node->value) {
                    TcTerm raw = (TcTerm)node->value;
                    TcTerm parent = raw & ~TC_PARENT_HAS_SLOT;
                    if (parent == (TcTerm)i || parent >= extent || !marked(&r, parent)) {
                        TcTerm next_p = (raw & TC_PARENT_HAS_SLOT)
                            ? ((TcTerm)i | TC_PARENT_HAS_SLOT)
                            : ((t->extra_indexed || t->digits) ? (TcTerm)i : 0u);
                        if (next_p != raw)
                            node->value = tc_expression_word(tc_expression_label(node->value), next_p);
                    }
                }
            }
        }
    } else {
        if (fast_unindex) {
            for (size_t i = extent; i < t->nodes; ++i)
                if (t->node[i].kind != TC_RECYCLED_NODE) unindex_dead_node(t, (TcTerm)i);
        }

        size_t ipos = 0, bpos = 0;
        TcTerm recycled = 0, recycled_max = 0;
        for (size_t i = extent; i-- > 1;) {
            TcNode *node = t->node + i;
            if (!marked(&r, i)) {
                if (fast_unindex && node->kind != TC_RECYCLED_NODE) unindex_dead_node(t, (TcTerm)i);
                *node = (TcNode){.kind = TC_RECYCLED_NODE, .start = recycled};
                if (!recycled_max) recycled_max = (TcTerm)i;
                recycled = (TcTerm)i;
                continue;
            }
            if (node->kind == TC_EXPRESSION && (TcTerm)node->value) {
                TcTerm raw = (TcTerm)node->value;
                TcTerm parent = raw & ~TC_PARENT_HAS_SLOT;
                if (parent == (TcTerm)i || parent >= extent || !marked(&r, parent)) {
                    /* ParentIndex.Siblings.sweep: keep tombstone when TC_PARENT_HAS_SLOT is set
                     * (or when extra/digit keys may shadow), otherwise vacate cleanly to 0. */
                    TcTerm next_p = (raw & TC_PARENT_HAS_SLOT)
                        ? ((TcTerm)i | TC_PARENT_HAS_SLOT)
                        : ((t->extra_indexed || t->digits) ? (TcTerm)i : 0u);
                    if (next_p != raw)
                        node->value = tc_expression_word(tc_expression_label(node->value), next_p);
                }
            }
            /* Weak parents can refer to an unmarked, younger term even
             * when the current record is old. Clear them before skipping. */
            if (append && i < prefix->extent && (prefix->bits[i >> 3] & (1u << (i & 7)))) continue;
            if (node->kind == TC_EXPRESSION) {
                if (!(node->head & TC_INLINE_FLAG)) {
                    if (node->length) memcpy(items + ipos, t->item + node->start, (size_t)node->length * sizeof *items);
                    node->start = (uint32_t)(ii + ipos);
                    ipos += node->length;
                }
            } else if (tc_kind_has_bytes((TcKind)node->kind)) {
                if (node->length) memcpy(bytes + bpos, t->byte + node->start, node->length);
                node->start = (uint32_t)(bb + bpos);
                bpos += node->length;
            }
        }
        t->recycled = recycled;
        t->recycled_min = recycled;
        t->recycled_max = recycled_max;
    }
    if (append) {
        if (ni) memcpy(t->item + ii, items, ni * sizeof *items);
        if (nb) memcpy(t->byte + bb, bytes, nb);
        free(items);
        free(bytes);
        items = t->item;
        bytes = t->byte;
        icap = t->item_cap;
        bcap = t->byte_cap;
    }
    if (!fast_unindex) {
        if (t->compact_index) {
            size_t indexed = 0, overflows = 0;
            for (size_t bi = 0; bi < t->bucket_count; ++bi) {
                const CettaMamBucket10 *b = t->buckets + bi;
                for (uint8_t s = 0; s < b->count; ++s) {
                    TcTerm id = b->slot[s];
                    if (!marked(&r, id)) continue;
                    if (extra_skip.used) {
                        TcTerm c = tc_memo_get(&extra_skip, id);
                        if (c) { tc_memo_replace(&extra_skip, id, c - 1u); continue; }
                    }
                    cetta_mam_b10_insert_raw(new_buckets, target_buckets, &overflows,
                                             tc_primary_hash_items(t, id, items), id);
                    ++indexed;
                }
            }
            size_t kept_extra = 0;
            for (size_t k = 0; k < t->extra_keys_len; ++k) {
                TcExtraKey e = t->extra_keys[k];
                if (!marked(&r, e.id)) continue;
                t->extra_keys[kept_extra++] = e;
                cetta_mam_b10_insert_raw(new_buckets, target_buckets, &overflows, e.hash, e.id);
                ++indexed;
            }
            t->extra_keys_len = kept_extra;
            t->extra_indexed = kept_extra > 0;
            t->indexed = indexed;
            t->bucket_overflows = overflows;
            t->compact_deletes = 0;
        } else {
            size_t indexed = 0;
            for (size_t j = 0; j < t->slots; ++j) {
                uint64_t entry = t->slot[j];
                TcTerm id = (TcTerm)entry;
                if (!id || !marked(&r, id)) continue;
                size_t slot = (entry >> 32) & (slots - 1);
                while (table[slot]) slot = (slot + 1) & (slots - 1);
                table[slot] = entry;
                ++indexed;
            }
            t->indexed = indexed;
        }
    }
    forget_discarded_heads(t, &r);
    /* The names that a term was written with go with it. */
    if (!inc_sweep) {
        for (size_t i = 1; i < t->nodes && i < t->spelling_cap; ++i)
            if (i >= extent || t->node[i].kind == TC_RECYCLED_NODE) t->spelling[i] = 0;
    }
    if (!append) {
        free(t->item);
        free(t->byte);
    }
    if (!fast_unindex) {
        if (t->compact_index) {
            free(t->buckets);
            t->buckets = new_buckets;
            t->bucket_count = target_buckets;
        } else {
            free(t->slot);
            t->slot = table;
            t->slots = slots;
        }
    }
    t->item = items;
    t->items = nitem;
    t->item_cap = icap;
    t->byte = bytes;
    t->bytes = nbyte;
    t->byte_cap = bcap;
    t->nodes = extent;
    /* The nodes stay in their place. What is free behind them goes back if it is most of it. */
    size_t ncap = extent + extent / 4 + 8;
    TcNode *nodes = t->node_cap / 4 > ncap ? realloc(t->node, ncap * sizeof *nodes) : NULL;
    if (nodes) {
        t->node = nodes;
        t->node_cap = ncap;
    }
    t->live = alive;
    t->dirty_anchors = 0;
    t->dirty_anchor_overflow = false;
    t->reused_len = 0;
    t->reused_overflow = false;
    t->decided_len = 0;
    if (t->seen_cap && t->walk) memset(t->seen, 0, t->seen_cap * sizeof *t->seen);
    t->walk = 0;
    /* Retained projections must observe recycling even with counters off. */
    ++t->collections;
    t->last_collect_preserved_prefix = append;
    t->last_collect_has_prefix = prefix != NULL;
    if (prefix) {
        t->track_new = true;
        t->track_anchor_limit = (uint32_t)extent;
        t->track_reused_limit = (uint32_t)extent;
    } else {
        t->track_anchor_limit = t->track_new ? UINT32_MAX : 0u;
        t->track_reused_limit = t->track_new ? UINT32_MAX : 0u;
    }
    if (t->digits) tc_digits_collected(t);
    if (t->measure) t->copied_bytes += (ni * sizeof *items + nb) * (append ? 2 : 1);
    if (prefix) {
        free(prefix->bits);
        size_t stored = prefix->stored;
        if (SIZE_MAX-stored >= r.walk.translated.used) stored += r.walk.translated.used;
        else stored = SIZE_MAX;
        size_t next_pinned = append && prefix->pinned > pinned ? prefix->pinned : pinned;
        *prefix = (TcRootPrefix){prefix->groups, t, t->collections, r.bits, extent,
                                 nitem, nbyte, alive, stored, next_pinned};
        publish_stored(prefix, r.group);
        r.group = NULL;
        r.bits = NULL;
    }
    for (TcTermReader *reader = t->readers; reader; reader = reader->next) reader->collected(reader);
    ok = true;
done:
    free(extra_skip.slots);
    finish_walk(&r.walk);
    free_groups(r.group);
    free(r.stack);
    free(r.bits);
    if (!ok) {
        free(items);
        free(bytes);
        free(table);
        free(new_buckets);
    }
    return ok;
}

void tc_add_reader(TcTerms *t, TcTermReader *reader, void (*collected)(TcTermReader *)) {
    TcTermReader **last = &t->readers;
    while (*last) last = &(*last)->next;
    *reader = (TcTermReader){NULL, collected};
    *last = reader;
}

void tc_remove_reader(TcTerms *t, const TcTermReader *reader) {
    TcTermReader **at = &t->readers;
    while (*at != reader) at = &(*at)->next;
    *at = reader->next;
}

bool tc_terms_collect_from(TcTerms *t, size_t pinned, TcEnumerateRoots enumerate, const void *context) {
    return collect(t, pinned, enumerate, context, NULL);
}

bool tc_terms_collect_append(TcTerms *t, size_t pinned, TcEnumerateRoots additions,
                             const void *context, TcRootPrefix **prefix) {
    if (!prefix) return false;
    if (*prefix) return collect(t, pinned, additions, context, *prefix);
    TcRootPrefix *first = calloc(1, sizeof *first);
    if (!first || !collect(t, pinned, additions, context, first)) {
        free(first);
        return false;
    }
    *prefix = first;
    return true;
}

TcTermsMark tc_terms_mark(const TcTerms *t) {
    return (TcTermsMark){.nodes = t->nodes, .items = t->items, .bytes = t->bytes, .recycled = t->recycled_min,
                         .collections = t->collections};
}

/* A new term takes the lowest identifier that is free. So those below the
 * first one that was free at the mark are older, and those from its end on
 * are new. Between them the parts tell a new term, since they are only
 * appended. One without parts counts as older there. */
static bool newer(const TcTermsMark *mark, const TcNode *node, size_t id) {
    if (id >= mark->nodes) return true;
    if (node->kind == TC_EXPRESSION && (node->head & TC_INLINE_FLAG)) return false;
    return node->length && (node->kind == TC_EXPRESSION ? node->start >= mark->items :
                            tc_kind_has_bytes((TcKind)node->kind) && node->start >= mark->bytes);
}

/* Takes the terms that are dropped out of the index, in its place. A term
 * from `first` on stays if it is marked and below `extent`. An entry that a
 * search would not find any more, behind a free slot, moves up. */
static void thin_index(TcTerms *t, const TcRetainer *r, size_t first, size_t extent) {
    if (t->compact_index) {
        size_t indexed = 0;
        for (size_t bi = 0; bi < t->bucket_count; ++bi) {
            CettaMamBucket10 *b = t->buckets + bi;
            for (uint8_t s = 0; s < b->count;) {
                TcTerm id = b->slot[s];
                bool stays = id < first || (id < extent && marked(r, id));
                if (stays) { ++s; ++indexed; }
                else {
                    cetta_mam_b10_remove_slot(b, s);
                    t->compact_deletes = cetta_mam_b10_credit_add(t->compact_deletes, t->bucket_count, 1u);
                }
            }
        }
        size_t kept_extra = 0;
        for (size_t k = 0; k < t->extra_keys_len; ++k) {
            TcExtraKey e = t->extra_keys[k];
            if (e.id < first || (e.id < extent && marked(r, e.id)))
                t->extra_keys[kept_extra++] = e;
        }
        t->extra_keys_len = kept_extra;
        t->extra_indexed = kept_extra > 0;
        t->indexed = indexed;
        if (cetta_mam_b10_needs_repack(t->bucket_count, t->bucket_overflows, t->compact_deletes)) {
            t->compact_deletes = 0; /* spend credit on attempt, including allocation failure */
            size_t target = t->indexed >= t->bucket_count * 5u
                ? (t->bucket_count <= SIZE_MAX / 2u ? t->bucket_count * 2u : 0u)
                : t->bucket_count;
            if (target) (void)tc_compact_rehash(t, target);
        }
        return;
    }
    size_t mask = t->slots - 1, at = 0, indexed = 0;
    while (t->slot[at]) ++at;
    bool gap = false;
    for (size_t left = t->slots; left; --left) {
        at = (at + 1) & mask;
        uint64_t entry = t->slot[at];
        TcTerm id = (TcTerm)entry;
        if (!id) { gap = false; continue; }
        bool stays = id < first || (id < extent && marked(r, id));
        indexed += stays;
        if (stays && !gap) continue;
        gap = true;
        t->slot[at] = 0;
        if (!stays) continue;
        size_t slot = (entry >> 32) & mask;
        while (t->slot[slot]) slot = (slot + 1) & mask;
        t->slot[slot] = entry;
    }
    t->indexed = indexed;
}

/* Keep the weak link on an anchor only while its parent lives. An
 * indexed sibling may survive the parent, so retain the slot hint.
 * A surviving parent newer than the mark can go at the next collection
 * under this same mark. Keep that anchor in the change log. */
static bool weak_parent_new(TcTerms *t, const TcRetainer *r, const TcTermsMark *mark,
                            size_t extent, TcTerm anchor) {
    if (!anchor || anchor >= extent || !marked(r, anchor)) return false;
    TcNode *node = t->node + anchor;
    if (node->kind != TC_EXPRESSION) return false;
    TcTerm raw = (TcTerm)node->value;
    TcTerm parent = raw & ~TC_PARENT_HAS_SLOT;
    if (!parent || parent == anchor) return false;
    if (parent < extent && t->node[parent].kind != TC_RECYCLED_NODE && marked(r, parent))
        return newer(mark, t->node + parent, parent);
    TcTerm next = (raw & TC_PARENT_HAS_SLOT) ? (anchor | TC_PARENT_HAS_SLOT)
                    : ((t->extra_indexed || t->digits) ? anchor : 0u);
    node->value = tc_expression_word(tc_expression_label(node->value), next);
    return false;
}

static void clear_dead_anchors_new(TcTerms *t, const TcRetainer *r, const TcTermsMark *mark, size_t extent) {
    /* An append collection logs changes below its old extent only. A
     * surviving anchor at or above that limit was never logged, even
     * when the new mark happens to equal the limit. Cover both ranges.
     * With incomplete tracking, scan the surviving table once. */
    size_t first = t->track_new && !t->dirty_anchor_overflow ? t->track_anchor_limit : 0;
    size_t kept = 0;
    if (first) {
        for (size_t k = 0; k < t->dirty_anchors; ++k) {
            TcTerm a = t->dirty_anchor[k];
            if (weak_parent_new(t, r, mark, extent, a)) t->dirty_anchor[kept++] = a;
        }
    }
    t->dirty_anchors = kept;
    t->dirty_anchor_overflow = false;
    for (size_t i = first ? first : 1; i < extent; ++i)
        if (weak_parent_new(t, r, mark, extent, (TcTerm)i))
            tc_terms_note_dirty_anchor(t, (TcTerm)i);
}

bool tc_terms_collect_new(TcTerms *t, TcTermsMark *mark, TcEnumerateRoots enumerate, const void *context) {
    if (t->failed || t->base_nodes || !enumerate || t->collections != mark->collections || mark->nodes > t->nodes ||
        (t->inline_small && mark->recycled)) return false;
    bool incremental = t->track_new && !t->reused_overflow && !t->digits &&
                       t->track_reused_limit >= mark->nodes;
    const size_t first = incremental ? mark->nodes : (mark->recycled ? mark->recycled : mark->nodes);
    TcRetainer r = {.terms = t, .base = first, .nitem = mark->items, .nbyte = mark->bytes};
    uint32_t *items = NULL;
    char *bytes = NULL;
    bool ok = false;
    r.bits = calloc(((t->nodes - first) >> 3) + 1, 1);
    if (!r.bits) return false;
    if (incremental) {
        for (size_t k = 0; k < t->reused_len; ++k) {
            TcTerm id = t->reused[k];
            if (!id || id >= mark->nodes) continue;
            const TcNode *node = t->node + id;
            if (node->kind == TC_RECYCLED_NODE || !newer(mark, node, id)) continue;
            if (!tc_memo_put(&r.reused_map, id, 1)) goto done;
        }
        size_t new_suffix_live = 0;
        for (size_t i = mark->nodes; i < t->nodes; ++i)
            if (t->node[i].kind != TC_RECYCLED_NODE) ++new_suffix_live;
        r.alive = t->live - new_suffix_live - r.reused_map.used;
    } else {
        r.alive = first - 1;
        for (size_t i = first; i < mark->nodes; ++i) {
            const TcNode *node = t->node + i;
            if (node->kind == TC_RECYCLED_NODE || newer(mark, node, i)) continue;
            set_bit(&r, i);
            ++r.alive;
        }
        count_digits(&r, t, mark->nodes);
        TcTerm digit[3];
        for (int i = 0; tc_digits_constructors(t, digit) && i < 3; ++i)
            if (!tc_retain_term(&r, digit[i])) goto done;
    }
    if (!enumerate(&r, context)) goto done;
    size_t ni = r.nitem - mark->items, nb = r.nbyte - mark->bytes, extent = t->nodes;
    size_t dead_count = t->live - r.alive;
    bool fast_unindex = !t->extra_indexed && !t->digits &&
                        dead_count <= (t->compact_index ? t->bucket_count / 6u : t->slots / 64);
    items = malloc((ni + 1) * sizeof *items);
    bytes = malloc(nb + 1);
    if (!items || !bytes) goto done;
    ok = true;

    size_t ipos = 0, bpos = 0;
    if (incremental) {
        size_t min_extent = mark->nodes;
        if ((size_t)t->recycled_max + 1 > min_extent) min_extent = (size_t)t->recycled_max + 1;
        while (extent > min_extent && !marked(&r, extent - 1)) --extent;
        for (size_t i = t->nodes; i-- > mark->nodes;) {
            TcNode *node = t->node + i;
            if (node->kind == TC_RECYCLED_NODE) continue;
            if (!marked(&r, i)) {
                if (fast_unindex) unindex_dead_node(t, (TcTerm)i);
                if (i < extent) {
                    *node = (TcNode){.kind = TC_RECYCLED_NODE, .start = t->recycled};
                    t->recycled = (TcTerm)i;
                    if (!t->recycled_min || (TcTerm)i < t->recycled_min) t->recycled_min = (TcTerm)i;
                    if ((TcTerm)i > t->recycled_max) t->recycled_max = (TcTerm)i;
                }
            } else if (node->kind == TC_EXPRESSION) {
                if (!(node->head & TC_INLINE_FLAG)) {
                    if (node->length) memcpy(items + ipos, t->item + node->start, (size_t)node->length * sizeof *items);
                    node->start = (uint32_t)(mark->items + ipos);
                    ipos += node->length;
                }
            } else if (tc_kind_has_bytes((TcKind)node->kind)) {
                if (node->length) memcpy(bytes + bpos, t->byte + node->start, node->length);
                node->start = (uint32_t)(mark->bytes + bpos);
                bpos += node->length;
            }
        }
        size_t kept_reused = 0;
        for (size_t j = 0; j < r.reused_map.capacity; ++j) {
            TcTermEntry e = r.reused_map.slots[j];
            if (!e.value) continue;
            TcTerm id = (TcTerm)e.key;
            TcNode *node = t->node + id;
            if (e.value == 1) {
                if (fast_unindex) unindex_dead_node(t, id);
                *node = (TcNode){.kind = TC_RECYCLED_NODE, .start = t->recycled};
                t->recycled = id;
                if (!t->recycled_min || id < t->recycled_min) t->recycled_min = id;
                if (id > t->recycled_max) t->recycled_max = id;
            } else {
                if (node->kind == TC_EXPRESSION) {
                    if (!(node->head & TC_INLINE_FLAG)) {
                        if (node->length) memcpy(items + ipos, t->item + node->start, (size_t)node->length * sizeof *items);
                        node->start = (uint32_t)(mark->items + ipos);
                        ipos += node->length;
                    }
                } else if (tc_kind_has_bytes((TcKind)node->kind)) {
                    if (node->length) memcpy(bytes + bpos, t->byte + node->start, node->length);
                    node->start = (uint32_t)(mark->bytes + bpos);
                    bpos += node->length;
                }
                t->reused[kept_reused++] = id;
            }
        }
        t->reused_len = kept_reused;
    } else {
        while (extent > mark->nodes && !marked(&r, extent - 1)) --extent;
        if (fast_unindex) {
            for (size_t i = extent; i < t->nodes; ++i)
                if (t->node[i].kind != TC_RECYCLED_NODE) unindex_dead_node(t, (TcTerm)i);
        }
        t->reused_len = 0;
        t->reused_overflow = false;
        TcTerm recycled = 0, recycled_max = 0;
        for (size_t i = extent; i-- > first;) {
            TcNode *node = t->node + i;
            if (!marked(&r, i)) {
                if (fast_unindex && node->kind != TC_RECYCLED_NODE) unindex_dead_node(t, (TcTerm)i);
                *node = (TcNode){.kind = TC_RECYCLED_NODE, .start = recycled};
                if (!recycled_max) recycled_max = (TcTerm)i;
                recycled = (TcTerm)i;
            } else if (!newer(mark, node, i)) {
                continue;
            } else {
                if (node->kind == TC_EXPRESSION) {
                    if (!(node->head & TC_INLINE_FLAG)) {
                        if (node->length) memcpy(items + ipos, t->item + node->start, (size_t)node->length * sizeof *items);
                        node->start = (uint32_t)(mark->items + ipos);
                        ipos += node->length;
                    }
                } else if (tc_kind_has_bytes((TcKind)node->kind)) {
                    if (node->length) memcpy(bytes + bpos, t->byte + node->start, node->length);
                    node->start = (uint32_t)(mark->bytes + bpos);
                    bpos += node->length;
                }
                if (i < mark->nodes) tc_terms_note_reused(t, (TcTerm)i);
            }
        }
        t->recycled = recycled;
        t->recycled_min = recycled;
        t->recycled_max = recycled_max;
    }
    if (ni) memcpy(t->item + mark->items, items, ni * sizeof *items);
    if (nb) memcpy(t->byte + mark->bytes, bytes, nb);
    clear_dead_anchors_new(t, &r, mark, extent);
    t->track_new = true;
    t->track_anchor_limit = t->dirty_anchor_overflow ? 0u : UINT32_MAX;
    t->track_reused_limit = t->reused_overflow ? 0u : UINT32_MAX;
    if (!fast_unindex) thin_index(t, &r, incremental ? 1 : first, extent);
    forget_discarded_heads(t, &r);
    t->items = r.nitem;
    t->bytes = r.nbyte;
    t->nodes = extent;
    t->live = r.alive;
    t->decided_len = 0;
    t->last_collect_preserved_prefix = false;
    t->last_collect_has_prefix = false;
    mark->collections = ++t->collections;
    if (t->digits) tc_digits_collected(t);
    if (t->measure) t->copied_bytes += (ni * sizeof *items + nb) * 2;
    for (TcTermReader *reader = t->readers; reader; reader = reader->next) reader->collected(reader);
done:
    free(r.reused_map.slots);
    free(r.stack);
    free(r.bits);
    free(items);
    free(bytes);
    return ok;
}
