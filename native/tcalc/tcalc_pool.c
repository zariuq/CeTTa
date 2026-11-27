#include "tcalc_pool.h"
#include "tcalc_records.h"

#include <stdlib.h>
#include <string.h>

size_t tc_terms_live(const TcTerms *t) { return t->live; }
size_t tc_terms_extent(const TcTerms *t) { return t->nodes; }

static bool retain(const TcTerms *t, uint8_t *live, TcTerm *stack, size_t *pending, TcTerm id) {
    if (!id || id >= t->nodes || t->node[id].kind == TC_RECYCLED_NODE) return false;
    if (!live[id]) {
        live[id] = 1;
        stack[(*pending)++] = id;
    }
    return true;
}

bool tc_terms_collect(TcTerms *t, size_t pinned, const TcTerm *roots, size_t count) {
    if (t->failed || pinned > t->nodes) return false;
    uint8_t *live = calloc(t->nodes, 1);
    TcTerm *stack = malloc(t->nodes * sizeof *stack);
    uint32_t *items = NULL, *table = NULL;
    char *bytes = NULL;
    bool ok = false;
    if (!live || !stack) goto done;
    memset(live, 1, pinned);
    size_t pending = 0;
    for (size_t i = 0; i < count; ++i)
        if (!retain(t, live, stack, &pending, roots[i])) goto done;
    while (pending) {
        const TcNode node = t->node[stack[--pending]];
        if (node.kind != TC_EXPRESSION) continue;
        for (uint32_t i = 0; i < node.length; ++i)
            if (!retain(t, live, stack, &pending, t->item[node.start + i])) goto done;
    }

    size_t extent = t->nodes;
    while (extent > 1 && extent > pinned && !live[extent - 1]) --extent;
    size_t nitem = 0, nbyte = 0, alive = 0;
    for (size_t i = 1; i < extent; ++i) {
        if (!live[i]) continue;
        const TcNode node = t->node[i];
        ++alive;
        if (node.kind == TC_EXPRESSION) nitem += node.length;
        else if (node.kind == TC_STRING || node.kind == TC_SYMBOL) nbyte += node.length;
    }
    if (nitem > UINT32_MAX || nbyte > UINT32_MAX) goto done;
    size_t slots = 1024;
    while ((alive + 2) * 2 > slots) slots *= 2;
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
        if (!live[i]) {
            *node = (TcNode){.kind = TC_RECYCLED_NODE, .start = recycled};
            recycled = (TcTerm)i;
            continue;
        }
        if (node->length && node->kind == TC_EXPRESSION) {
            memcpy(items + ipos, t->item + node->start, (size_t)node->length * sizeof *items);
            node->start = (uint32_t)ipos;
            ipos += node->length;
        } else if (node->kind == TC_STRING || node->kind == TC_SYMBOL) {
            if (node->length) memcpy(bytes + bpos, t->byte + node->start, node->length);
            node->start = (uint32_t)bpos;
            bpos += node->length;
        }
        size_t slot = node->hash & (slots - 1);
        while (table[slot]) slot = (slot + 1) & (slots - 1);
        table[slot] = (uint32_t)i;
    }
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
    ok = true;
done:
    free(stack);
    free(live);
    if (!ok) {
        free(items);
        free(bytes);
        free(table);
    }
    return ok;
}
