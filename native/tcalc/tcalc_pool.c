#include "tcalc_pool.h"
#include "tcalc_digits.h"
#include "tcalc_records.h"
#include "tcalc_term_memo.h"

#include <stdlib.h>
#include <string.h>

size_t tc_terms_live(const TcTerms *t) { return t->live; }
size_t tc_terms_extent(const TcTerms *t) { return t->nodes; }
size_t tc_terms_size(const TcTerms *t) {
    return t->live * sizeof *t->node + t->items * sizeof *t->item + t->bytes + tc_digits_size(t);
}
uint64_t tc_terms_collections(const TcTerms *t) { return t->collections; }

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

static bool marked(const TcRetainer *r, size_t id) {
    return (r->bits[id >> 3] & (1u << (id & 7))) != 0;
}

static bool mark(TcRetainer *r, TcTerm id) {
    const TcTerms *t = r->terms;
    if (!id || id >= t->nodes) return false;
    if (marked(r, id)) return true;
    const TcNode *node = t->node + id;
    if (node->kind == TC_RECYCLED_NODE) return false;
    r->bits[id >> 3] |= (uint8_t)(1u << (id & 7));
    ++r->alive;
    if (node->kind != TC_EXPRESSION) {
        if (tc_kind_has_bytes((TcKind)node->kind)) r->nbyte += node->length;
        return true;
    }
    if (!node->length) return true;
    r->nitem += node->length;
    if (tc_is_number(t, id)) r->digits += tc_digits_of(t, id);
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

/* Finish each root immediately. For roots in dependency order the
 * stack rarely contains more than the current expression. A number
 * does not need its half, which can be made again. */
bool tc_retain_term(TcRetainer *r, TcTerm root) {
    if (!mark(r, root)) return false;
    const TcTerms *t = r->terms;
    while (r->pending) {
        const TcNode *node = t->node + r->stack[--r->pending];
        for (uint32_t i = 0; i < node->length; ++i) {
            uint32_t item = t->item[node->start + i];
            if (item < TC_HALF && !mark(r, item)) return false;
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
            if (node->kind != TC_EXPRESSION || !node->length || tc_is_number(t, term) ||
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
                    term = t->item[node->start];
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
                term = t->item[node->start + frame->count];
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
    if (t != prefix->terms || t->collections != prefix->collection) return 0;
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
        if (marked(r, i) && tc_is_number(t, (TcTerm)i)) r->digits += tc_digits_of(t, (TcTerm)i);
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

static void forget_heads(TcTerms *t, const TcRetainer *r) {
    /* These cached constructor numbers are weak references. */
    if (t->clauses_head && !marked(r, t->clauses_head)) t->clauses_head = 0;
    if (t->rest_head && !marked(r, t->rest_head)) t->rest_head = 0;
    if (t->await_head && !marked(r, t->await_head)) t->await_head = 0;
    if (t->whenever_head && !marked(r, t->whenever_head)) t->whenever_head = 0;
    if (t->quote_head && !marked(r, t->quote_head)) t->quote_head = 0;
    if (t->rewrite_label && !marked(r, t->rewrite_label)) t->rewrite_label = 0;
    if (t->rewrite_head && !marked(r, t->rewrite_head)) t->rewrite_head = 0;
    if (t->drop_head && !marked(r, t->drop_head)) t->drop_head = 0;
}

static bool collect(TcTerms *t, size_t pinned, TcEnumerateRoots enumerate,
                    const void *context, TcRootPrefix *prefix) {
    if (t->failed || pinned > t->nodes || !enumerate) return false;
    TcRetainer r = {.prefix=prefix, .terms=t, .bits=calloc((t->nodes >> 3) + 1, 1)};
    if (!r.bits) return false;
    if (prefix && prefix->bits) {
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
    count_digits(&r, t, prefix ? prefix->extent : 0);
    uint32_t *items = NULL;
    uint64_t *table = NULL;
    char *bytes = NULL;
    bool ok = false;
    /* A reused low id can contain a child above the current pin boundary. */
    for (size_t i = 1; i < pinned; ++i)
        if (t->node[i].kind != TC_RECYCLED_NODE && !tc_retain_term(&r, (TcTerm)i)) goto done;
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
    size_t indexed = 0;
    for (size_t j = 0; j < t->slots; ++j)
        if (t->slot[j] && marked(&r, (TcTerm)t->slot[j])) ++indexed;
    size_t slots = 1024;
    while ((indexed + 2) * 2 > slots) slots *= 2;
    /* The previous collection left the retained data in contiguous
     * prefixes. Newly allocated records append to them, including those
     * that use a recycled identifier. Only the suffix needs packing. */
    bool append = prefix && prefix->bits;
    size_t ii = append ? prefix->nitem : 0, bb = append ? prefix->nbyte : 0;
    size_t ni = nitem - ii, nb = nbyte - bb;
    size_t icap = ni < 8 ? 8 : ni + ni / 4;
    size_t bcap = nb < 8 ? 8 : nb + nb / 4;
    items = malloc(icap * sizeof *items);
    bytes = malloc(bcap);
    table = calloc(slots, sizeof *table);
    if (!items || !bytes || !table) goto done;

    size_t ipos = 0, bpos = 0;
    TcTerm recycled = 0;
    for (size_t i = extent; i-- > 1;) {
        TcNode *node = t->node + i;
        if (!marked(&r, i)) {
            *node = (TcNode){.kind = TC_RECYCLED_NODE, .start = recycled};
            recycled = (TcTerm)i;
            continue;
        }
        if (node->kind == TC_EXPRESSION && (TcTerm)node->value &&
            ((TcTerm)node->value == i || !marked(&r, (TcTerm)node->value)))
            node->value = tc_expression_word(tc_expression_label(node->value), 0);
        /* Weak parents can refer to an unmarked, younger term even
         * when the current record is old. Clear them before skipping. */
        if (append && i < prefix->extent && (prefix->bits[i >> 3] & (1u << (i & 7)))) continue;
        if (node->kind == TC_EXPRESSION) {
            if (node->length) memcpy(items + ipos, t->item + node->start, (size_t)node->length * sizeof *items);
            node->start = (uint32_t)(ii + ipos);
            ipos += node->length;
        } else if (tc_kind_has_bytes((TcKind)node->kind)) {
            if (node->length) memcpy(bytes + bpos, t->byte + node->start, node->length);
            node->start = (uint32_t)(bb + bpos);
            bpos += node->length;
        }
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
    indexed = 0;
    for (size_t j = 0; j < t->slots; ++j) {
        uint64_t entry = t->slot[j];
        TcTerm id = (TcTerm)entry;
        if (!id || !marked(&r, id)) continue;
        const TcNode *node = t->node + id;
        TcTerm anchor = node->kind == TC_EXPRESSION && !tc_is_number(t, id) ?
            tc_parent_anchor(t, items + node->start, node->length) : 0;
        if (anchor && !(TcTerm)t->node[anchor].value) {
            TcTerm label = tc_expression_label(t->node[anchor].value);
            t->node[anchor].value = tc_expression_word(label, id);
        } else {
            size_t slot = (entry >> 32) & (slots - 1);
            while (table[slot]) slot = (slot + 1) & (slots - 1);
            table[slot] = entry;
            ++indexed;
        }
    }
    t->indexed = indexed;
    forget_heads(t, &r);
    /* The names that a term was written with go with it. */
    for (size_t i = 1; i < t->nodes && i < t->spelling_cap; ++i)
        if (i >= extent || t->node[i].kind == TC_RECYCLED_NODE) t->spelling[i] = 0;
    if (!append) {
        free(t->item);
        free(t->byte);
    }
    free(t->slot);
    t->item = items;
    t->items = nitem;
    t->item_cap = icap;
    t->byte = bytes;
    t->bytes = nbyte;
    t->byte_cap = bcap;
    t->slot = table;
    t->slots = slots;
    t->nodes = extent;
    /* The nodes stay in their place. What is free behind them goes back if it is most of it. */
    size_t ncap = extent + extent / 4 + 8;
    TcNode *nodes = t->node_cap / 4 > ncap ? realloc(t->node, ncap * sizeof *nodes) : NULL;
    if (nodes) {
        t->node = nodes;
        t->node_cap = ncap;
    }
    t->live = alive;
    t->recycled = recycled;
    t->decided_len = 0;
    if (t->seen_cap) memset(t->seen, 0, t->seen_cap * sizeof *t->seen);
    t->walk = 0;
    /* Retained projections must observe recycling even with counters off. */
    ++t->collections;
    if (t->digits) tc_digits_collected(t);
    if (t->measure) t->copied_bytes += (ni * sizeof *items + nb) * (append ? 2 : 1);
    if (prefix) {
        free(prefix->bits);
        size_t stored = prefix->stored;
        if (SIZE_MAX-stored >= r.walk.translated.used) stored += r.walk.translated.used;
        else stored = SIZE_MAX;
        *prefix = (TcRootPrefix){prefix->groups, t, t->collections, r.bits, extent, nitem, nbyte, alive, stored};
        publish_stored(prefix, r.group);
        r.group = NULL;
        r.bits = NULL;
    }
    for (TcTermReader *reader = t->readers; reader; reader = reader->next) reader->collected(reader);
    ok = true;
done:
    finish_walk(&r.walk);
    free_groups(r.group);
    free(r.stack);
    free(r.bits);
    if (!ok) {
        free(items);
        free(bytes);
        free(table);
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
    return (TcTermsMark){.nodes = t->nodes, .items = t->items, .bytes = t->bytes, .recycled = t->recycled,
                         .collections = t->collections};
}

/* A new term takes the lowest identifier that is free. So those below the
 * first one that was free at the mark are older, and those from its end on
 * are new. Between them the parts tell a new term, since they are only
 * appended. One without parts counts as older there. */
static bool newer(const TcTermsMark *mark, const TcNode *node, size_t id) {
    if (id >= mark->nodes) return true;
    return node->length && (node->kind == TC_EXPRESSION ? node->start >= mark->items :
                            tc_kind_has_bytes((TcKind)node->kind) && node->start >= mark->bytes);
}

/* Takes the terms that are dropped out of the index, in its place. A term
 * from `first` on stays if it is marked and below `extent`. An entry that a
 * search would not find any more, behind a free slot, moves up. */
static void thin_index(TcTerms *t, const TcRetainer *r, size_t first, size_t extent) {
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

bool tc_terms_collect_new(TcTerms *t, TcTermsMark *mark, TcEnumerateRoots enumerate, const void *context) {
    if (t->failed || !enumerate || t->collections != mark->collections) return false;
    const size_t first = mark->recycled ? mark->recycled : mark->nodes;
    TcRetainer r = {.terms = t, .bits = calloc((t->nodes >> 3) + 1, 1), .nitem = mark->items, .nbyte = mark->bytes, .alive = first - 1};
    uint32_t *items = NULL;
    char *bytes = NULL;
    bool ok = false;
    if (!r.bits) return false;
    memset(r.bits, UINT8_MAX, first >> 3);
    for (size_t i = first & ~(size_t)7; i < mark->nodes; ++i) {
        const TcNode *node = t->node + i;
        if (i >= first && (node->kind == TC_RECYCLED_NODE || newer(mark, node, i))) continue;
        r.bits[i >> 3] |= (uint8_t)(1u << (i & 7));
        r.alive += i >= first;
    }
    count_digits(&r, t, mark->nodes);
    TcTerm digit[3];
    for (int i = 0; tc_digits_constructors(t, digit) && i < 3; ++i)
        if (!tc_retain_term(&r, digit[i])) goto done;
    if (!enumerate(&r, context)) goto done;
    size_t ni = r.nitem - mark->items, nb = r.nbyte - mark->bytes, extent = t->nodes;
    items = malloc((ni + 1) * sizeof *items);
    bytes = malloc(nb + 1);
    if (!items || !bytes) goto done;
    ok = true;

    while (extent > mark->nodes && !marked(&r, extent - 1))
        extent -= !(extent & 7) && extent - mark->nodes >= 8 && !r.bits[(extent - 1) >> 3] ? 8 : 1;
    size_t ipos = 0, bpos = 0;
    TcTerm recycled = 0;
    for (size_t i = extent; i-- > first;) {
        TcNode *node = t->node + i;
        if (!marked(&r, i)) {
            *node = (TcNode){.kind = TC_RECYCLED_NODE, .start = recycled};
            recycled = (TcTerm)i;
        } else if (!newer(mark, node, i)) {
            continue;
        } else if (node->kind == TC_EXPRESSION) {
            if (node->length) memcpy(items + ipos, t->item + node->start, (size_t)node->length * sizeof *items);
            node->start = (uint32_t)(mark->items + ipos);
            ipos += node->length;
        } else if (tc_kind_has_bytes((TcKind)node->kind)) {
            if (node->length) memcpy(bytes + bpos, t->byte + node->start, node->length);
            node->start = (uint32_t)(mark->bytes + bpos);
            bpos += node->length;
        }
    }
    if (ni) memcpy(t->item + mark->items, items, ni * sizeof *items);
    if (nb) memcpy(t->byte + mark->bytes, bytes, nb);
    /* A weak parent can be newer than its item. If it goes, the index can still have other parents of the item, which
     * says so by itself in this place (tc_parent_anchor). */
    for (size_t i = 1; i < extent; ++i) {
        TcNode *node = t->node + i;
        TcTerm parent = node->kind == TC_EXPRESSION ? (TcTerm)node->value : 0;
        if (parent >= first && (parent >= extent || !marked(&r, parent)))
            node->value = tc_expression_word(tc_expression_label(node->value), (TcTerm)i);
    }
    thin_index(t, &r, first, extent);
    forget_heads(t, &r);
    t->items = r.nitem;
    t->bytes = r.nbyte;
    t->nodes = extent;
    t->live = r.alive;
    t->recycled = recycled;
    t->decided_len = 0;
    mark->collections = ++t->collections;
    if (t->digits) tc_digits_collected(t);
    if (t->measure) t->copied_bytes += (ni * sizeof *items + nb) * 2;
    for (TcTermReader *reader = t->readers; reader; reader = reader->next) reader->collected(reader);
done:
    free(r.stack);
    free(r.bits);
    free(items);
    free(bytes);
    return ok;
}
