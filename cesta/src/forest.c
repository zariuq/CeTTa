#include "cesta.h"

#include <limits.h>
#include <stdlib.h>
#include <string.h>

typedef struct { int production, node; size_t dot, origin; } Item;
typedef struct {
    Item *items;
    size_t len, capacity, cursor;
    int *slots;
    size_t used, room;
} Chart;
typedef struct {
    const CeGrammar *grammar;
    CeForest *forest;
    Chart *charts;
} Earley;

void ce_forest_free(CeForest *f) {
    for (size_t i = 0; i < f->len; ++i) free(f->nodes[i].alternatives);
    free(f->nodes);
    memset(f, 0, sizeof(*f));
    f->root = -1;
}

/* Nodes with the same right edge are built together. A slot holds a
 * stable node index, so neither forest growth nor rehashing can change
 * the order of nodes or packed alternatives. */
static size_t node_hash(const CeForestNode *n) {
    uint64_t h = (uint32_t)n->symbol | ((uint64_t)(uint32_t)n->production << 32);
    h = (h ^ n->kind) * UINT64_C(1099511628211);
    h = (h ^ n->dot) * UINT64_C(1099511628211);
    h = (h ^ n->begin) * UINT64_C(1099511628211);
    h = (h ^ n->end) * UINT64_C(1099511628211);
    h = (h ^ (h >> 33)) * UINT64_C(0xff51afd7ed558ccd);
    return (size_t)(h ^ (h >> 33));
}

static void reindex(Chart *chart, const CeForest *f) {
    size_t room = chart->room ? chart->room*2 : 32;
    int *slots = ce_resize(NULL,room,sizeof(*slots));
    for (size_t i = 0; i < room; ++i) slots[i] = -1;
    for (size_t i = 0; i < chart->room; ++i) if (chart->slots[i] >= 0) {
        int id = chart->slots[i];
        size_t at = node_hash(&f->nodes[id]) & (room-1);
        while (slots[at] >= 0) at = (at+1) & (room-1);
        slots[at] = id;
    }
    free(chart->slots);
    chart->slots = slots;
    chart->room = room;
}

static int node(Earley *e, unsigned kind, int symbol, int production,
                size_t dot, size_t begin, size_t end) {
    CeForest *f = e->forest;
    CeForestNode key = {kind,symbol,production,dot,begin,end,NULL,0,{NULL,0}};
    Chart *chart = &e->charts[end];
    if (chart->used >= chart->room/2) reindex(chart,f);
    size_t at = node_hash(&key) & (chart->room-1);
    while (chart->slots[at] >= 0) {
        int id = chart->slots[at];
        const CeForestNode *n = &f->nodes[id];
        if (n->kind == kind && n->symbol == symbol && n->production == production &&
            n->dot == dot && n->begin == begin && n->end == end) return id;
        at = (at+1) & (chart->room-1);
    }
    if (f->len > INT_MAX) { fputs("cesta: too many forest nodes\n",stderr); exit(2); }
    if (f->len == f->capacity) {
        f->capacity = f->capacity ? f->capacity*2 : 64;
        f->nodes = ce_resize(f->nodes, f->capacity, sizeof(*f->nodes));
    }
    int id = (int)f->len++;
    f->nodes[id] = key;
    chart->slots[at] = id;
    ++chart->used;
    return id;
}
static void pack(Earley *e, int id, int production, int left, int right) {
    CeForestNode *n = &e->forest->nodes[id];
    for (size_t i = 0; i < n->len; ++i) {
        CePacked p = n->alternatives[i];
        if (p.production == production && p.left == left && p.right == right) return;
    }
    n->alternatives = ce_resize(n->alternatives, n->len+1, sizeof(*n->alternatives));
    n->alternatives[n->len++] = (CePacked){production,left,right};
}
static int add(Earley *e, size_t end, int production, size_t dot,
               size_t origin, int left, int right) {
    Chart *chart = &e->charts[end];
    /* A chart descriptor has exactly the identity of its prefix node. */
    size_t before = e->forest->len;
    int id = node(e, CE_FOREST_PREFIX, -1, production, dot, origin, end);
    if (e->forest->len != before) {
        if (chart->len == chart->capacity) {
            chart->capacity = chart->capacity ? chart->capacity*2 : 8;
            chart->items = ce_resize(chart->items,chart->capacity,sizeof(*chart->items));
        }
        chart->items[chart->len++] = (Item){production,id,dot,origin};
        ++e->forest->descriptors;
    }
    pack(e, id, production, left, right);
    return id;
}

/* During closure even a new nullable descriptor can meet an earlier
 * waiter. After closure only completions from a later position consult
 * this chart. Retain the nonterminal waiters in their original order.
 * In particular, long right-recursive lists no longer scan every
 * earlier completed suffix for every new completion. */
static void close_chart(Earley *e, size_t end) {
    Chart *chart = &e->charts[end];
    size_t kept = 0;
    for (size_t i = 0; i < chart->len; ++i) {
        Item item = chart->items[i];
        const CeProduction *p = &e->grammar->productions[item.production];
        if (item.dot < p->len && e->grammar->symbols[p->rhs[item.dot]].kind == CE_NONTERMINAL)
            chart->items[kept++] = item;
    }
    if (!kept) { free(chart->items); chart->items = NULL; }
    else if (kept < chart->capacity/2)
        chart->items = ce_resize(chart->items,kept,sizeof(*chart->items));
    free(chart->slots);
    *chart = (Chart){.items=chart->items,.len=kept};
}

bool ce_parse(const CeGrammar *g, const CeTokens *tokens, int entry,
              CeForest *out, CeError *error) {
    return ce_parse_with_fallback(g,tokens,entry,NULL,out,error);
}

bool ce_parse_with_fallback(const CeGrammar *g, const CeTokens *tokens, int entry,
                            const int *fallback, CeForest *out, CeError *error) {
    memset(out, 0, sizeof(*out)); out->root = -1;
    if (tokens->len == SIZE_MAX) return ce_error(error,0,"too many tokens");
    if (fallback) for (size_t i = 0; i < tokens->len; ++i) {
        int symbol = fallback[i];
        if (symbol != -1 && ((size_t)symbol >= g->nsymbols || g->symbols[symbol].kind == CE_NONTERMINAL))
            return ce_error(error,tokens->data[i].offset,"invalid fallback terminal");
    }
    Chart *charts = calloc(tokens->len+1, sizeof(*charts));
    if (!charts) { fputs("cesta: out of memory\n", stderr); exit(2); }
    Earley e = {g,out,charts};
    for (size_t p = 0; p < g->nproductions; ++p)
        if (g->productions[p].lhs == entry && !g->productions[p].internal) add(&e, 0, (int)p, 0, 0, -1, -1);
    size_t furthest = 0;
    for (size_t end = 0; end <= tokens->len; ++end) {
        if (charts[end].len) furthest = end;
        while (charts[end].cursor < charts[end].len) {
            Item item = charts[end].items[charts[end].cursor++];
            const CeProduction *p = &g->productions[item.production];
            if (item.dot == p->len) {
                int complete = node(&e, CE_FOREST_SYMBOL, p->lhs, -1, 0, item.origin, end);
                pack(&e, complete, item.production, item.node, -1);
                if (p->lhs == entry && !item.origin && end == tokens->len) out->root = complete;
                for (size_t i = 0; i < charts[item.origin].len; ++i) {
                    Item waiting = charts[item.origin].items[i];
                    const CeProduction *wp = &g->productions[waiting.production];
                    if (waiting.dot < wp->len && wp->rhs[waiting.dot] == p->lhs)
                        add(&e, end, waiting.production, waiting.dot+1, waiting.origin, waiting.node, complete);
                }
            } else {
                int symbol = p->rhs[item.dot];
                if (g->symbols[symbol].kind == CE_NONTERMINAL) {
                    for (size_t q = 0; q < g->nproductions; ++q)
                        if (g->productions[q].lhs == symbol && !g->productions[q].internal)
                            add(&e, end, (int)q, 0, end, -1, -1);
                    /* Nullable completions may have been processed before this waiter. */
                    for (size_t j = 0; j < charts[end].len; ++j) {
                        Item finished = charts[end].items[j];
                        const CeProduction *fp = &g->productions[finished.production];
                        if (finished.origin == end && finished.dot == fp->len && fp->lhs == symbol) {
                            int complete = node(&e, CE_FOREST_SYMBOL, symbol, -1, 0, end, end);
                            pack(&e, complete, finished.production, finished.node, -1);
                            add(&e, end, item.production, item.dot+1, item.origin, item.node, complete);
                        }
                    }
                } else if (g->c_scope && (symbol == g->variable_terminal || symbol == g->typedef_terminal)) {
                    /* The raw syntax forest keeps both classifications; scoped LR selects one. */
                    int token = node(&e, CE_FOREST_SYMBOL, symbol, -1, 0, end, end);
                    add(&e, end, item.production, item.dot+1, item.origin, item.node, token);
                } else if (end < tokens->len && ce_token_matches(g, item.production, symbol, &tokens->data[end])) {
                    int token = node(&e, CE_FOREST_SYMBOL, symbol, -1, 0, end, end+1);
                    out->nodes[token].spelling = tokens->data[end].text;
                    add(&e, end+1, item.production, item.dot+1, item.origin, item.node, token);
                }
            }
        }
        /* Wait for every prediction and nullable completion at this
         * position. Any successful primary scan has populated end+1.
         * With none, all items expecting the alternative may advance. */
        if (fallback && end < tokens->len && fallback[end] >= 0 && !charts[end+1].len) {
            int symbol = fallback[end];
            for (size_t i = 0; i < charts[end].len; ++i) {
                Item item = charts[end].items[i];
                const CeProduction *p = &g->productions[item.production];
                if (item.dot == p->len || p->rhs[item.dot] != symbol) continue;
                int token = node(&e,CE_FOREST_SYMBOL,symbol,-1,0,end,end+1);
                out->nodes[token].spelling = tokens->data[end].text;
                add(&e,end+1,item.production,item.dot+1,item.origin,item.node,token);
            }
        }
        close_chart(&e,end);
    }
    for (size_t i = 0; i <= tokens->len; ++i) free(charts[i].items);
    free(charts);
    if (out->root < 0) {
        size_t offset = furthest < tokens->len ? tokens->data[furthest].offset :
                        tokens->len ? tokens->data[tokens->len-1].offset+tokens->data[tokens->len-1].text.len : 0;
        return ce_error(error, offset, "syntax rejected after %zu of %zu tokens", furthest, tokens->len);
    }
    return true;
}

unsigned ce_forest_count(const CeForest *f, unsigned ceiling) {
    if (!ceiling || f->root < 0) return 0;
    unsigned *memo = calloc(f->len, sizeof(*memo));
    unsigned char *active = calloc(f->len, 1);
    if (!memo || !active) { fputs("cesta: out of memory\n", stderr); exit(2); }
    typedef struct { int node; size_t alternative; unsigned total, left, stage; } Frame;
    size_t capacity = 64;
    Frame *stack = ce_resize(NULL,capacity,sizeof(*stack)); size_t len = 1;
    stack[0] = (Frame){f->root,0,0,0,0}; active[f->root] = 1;
    while (len) {
        Frame *frame = &stack[len-1]; const CeForestNode *node = &f->nodes[frame->node];
        if (!node->len || frame->alternative == node->len || frame->total == ceiling) {
            memo[frame->node] = node->len ? frame->total : 1;
            active[frame->node] = 0; --len; continue;
        }
        CePacked alt = node->alternatives[frame->alternative];
        int child = frame->stage ? alt.right : alt.left;
        if (child >= 0 && !memo[child] && !active[child]) {
            if (len == capacity) { capacity *= 2; stack = ce_resize(stack,capacity,sizeof(*stack)); }
            stack[len++] = (Frame){child,0,0,0,0}; active[child] = 1; continue;
        }
        unsigned value = child < 0 ? 1 : memo[child] ? memo[child] : ceiling;
        if (!frame->stage) { frame->left = value; frame->stage = 1; }
        else {
            unsigned product = frame->left > ceiling/value ? ceiling : frame->left*value;
            frame->total = product >= ceiling-frame->total ? ceiling : frame->total+product;
            ++frame->alternative; frame->stage = 0;
        }
    }
    unsigned result = memo[f->root]; free(stack);
    free(memo); free(active);
    return result;
}
