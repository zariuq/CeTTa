#include "tcalc_pool.h"
#include "tcalc_records.h"

#include <stdlib.h>
#include <string.h>

size_t tc_terms_live(const TcTerms *t) { return t->live; }
size_t tc_terms_extent(const TcTerms *t) { return t->nodes; }

struct TcRetainer {
    const TcTerms *terms;
    uint8_t *bits;
    TcTerm *stack;
    size_t pending, capacity;
};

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
    if (node->kind != TC_EXPRESSION || !node->length) return true;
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
 * stack rarely contains more than the current expression. */
bool tc_retain_term(TcRetainer *r, TcTerm root) {
    if (!mark(r, root)) return false;
    const TcTerms *t = r->terms;
    while (r->pending) {
        const TcNode *node = t->node + r->stack[--r->pending];
        for (uint32_t i = 0; i < node->length; ++i)
            if (!mark(r, t->item[node->start + i])) return false;
    }
    return true;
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

bool tc_terms_collect_from(TcTerms *t, size_t pinned, TcEnumerateRoots enumerate, const void *context) {
    if (t->failed || pinned > t->nodes || !enumerate) return false;
    TcRetainer r = {.terms=t, .bits=calloc((t->nodes >> 3) + 1, 1)};
    if (!r.bits) return false;
    uint32_t *items = NULL;
    uint64_t *table = NULL;
    char *bytes = NULL;
    bool ok = false;
    /* A reused low id can contain a child above the current pin boundary. */
    for (size_t i = 1; i < pinned; ++i)
        if (t->node[i].kind != TC_RECYCLED_NODE && !tc_retain_term(&r, (TcTerm)i)) goto done;
    if (!enumerate(&r, context)) goto done;
    free(r.stack);
    r.stack = NULL;

    size_t extent = t->nodes;
    while (extent > 1 && extent > pinned && !marked(&r, extent - 1)) --extent;
    size_t nitem = 0, nbyte = 0, alive = 0;
    for (size_t i = 1; i < extent; ++i) {
        if (!marked(&r, i)) continue;
        const TcNode node = t->node[i];
        ++alive;
        if (node.kind == TC_EXPRESSION) nitem += node.length;
        else if (tc_kind_has_bytes((TcKind)node.kind)) nbyte += node.length;
    }
    if (nitem > UINT32_MAX || nbyte > UINT32_MAX) goto done;
    size_t indexed = 0;
    for (size_t j = 0; j < t->slots; ++j)
        if (t->slot[j] && marked(&r, (TcTerm)t->slot[j])) ++indexed;
    size_t slots = 1024;
    while ((indexed + 2) * 2 > slots) slots *= 2;
    size_t icap = nitem < 8 ? 8 : nitem + nitem / 4;
    size_t bcap = nbyte < 8 ? 8 : nbyte + nbyte / 4;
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
        if (node->kind == TC_EXPRESSION && node->value && !marked(&r, (TcTerm)node->value))
            node->value = 0;
        if (node->kind == TC_EXPRESSION) {
            if (node->length) memcpy(items + ipos, t->item + node->start, (size_t)node->length * sizeof *items);
            node->start = (uint32_t)ipos;
            ipos += node->length;
        } else if (tc_kind_has_bytes((TcKind)node->kind)) {
            if (node->length) memcpy(bytes + bpos, t->byte + node->start, node->length);
            node->start = (uint32_t)bpos;
            bpos += node->length;
        }
    }
    indexed = 0;
    for (size_t j = 0; j < t->slots; ++j) {
        uint64_t entry = t->slot[j];
        TcTerm id = (TcTerm)entry;
        if (!id || !marked(&r, id)) continue;
        const TcNode *node = t->node + id;
        TcTerm anchor = node->kind == TC_EXPRESSION ?
            tc_parent_anchor(t, items + node->start, node->length) : 0;
        if (anchor && !t->node[anchor].value) {
            t->node[anchor].value = id;
        } else {
            size_t slot = (entry >> 32) & (slots - 1);
            while (table[slot]) slot = (slot + 1) & (slots - 1);
            table[slot] = entry;
            ++indexed;
        }
    }
    t->indexed = indexed;
    free(t->item);
    free(t->byte);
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
    t->live = alive;
    t->recycled = recycled;
    t->decided_len = 0;
    if (t->seen_cap) memset(t->seen, 0, t->seen_cap * sizeof *t->seen);
    t->walk = 0;
    /* Retained projections must observe recycling even with counters off. */
    ++t->collections;
    if (t->measure) t->copied_bytes += nitem * sizeof *items + nbyte;
    ok = true;
done:
    free(r.stack);
    free(r.bits);
    if (!ok) {
        free(items);
        free(bytes);
        free(table);
    }
    return ok;
}
