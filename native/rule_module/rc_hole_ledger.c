/* rc_hole_ledger.c - the holes that incomplete proofs leave (rc_hole_ledger.h). */
#include "rc_hole_ledger.h"

#include <stdlib.h>
#include <string.h>

typedef struct {
    uint32_t name_id;
    char *name;
    char *owner;
    uint32_t owner_id;
    uint32_t index;
    uint64_t line;
    char *kind;
    char *statement;
    char **hints;
    uint32_t hint_count;
    RcHoleStatus status;
    uint32_t *fill_axioms;
    uint32_t fill_axiom_count;
    uint32_t *fill_holes;
    uint32_t fill_hole_count;
} RcHoleEntry;

struct RcHoleLedger {
    RcHoleAlloc alloc;
    RcHoleEntry *entries;
    uint32_t len, cap;
    uint32_t open_count;
    uint32_t filled_count;
    /* Open-addressing index: name_id -> entry_pos + 1 (for name_id != 0). */
    uint32_t *id_slots;
    uint32_t id_cap, id_len;
    /* Open-addressing index: FNV-1a(name) -> entry_pos + 1. */
    uint32_t *name_slots;
    uint32_t name_cap, name_len;
};

static void *hl_alloc(const RcHoleAlloc *a, size_t n) { return a->alloc(n ? n : 1u); }
static void *hl_realloc(const RcHoleAlloc *a, void *p, size_t n) { return a->realloc(p, n ? n : 1u); }
static void hl_free(const RcHoleAlloc *a, void *p) { if (p) a->free(p); }

static char *hl_strdup(const RcHoleAlloc *a, const char *s) {
    if (!s)
        s = "";
    size_t n = strlen(s);
    char *copy = hl_alloc(a, n + 1u);
    if (copy)
        memcpy(copy, s, n + 1u);
    return copy;
}

static uint32_t hash_str(const char *s) {
    uint32_t h = UINT32_C(2166136261);
    for (const unsigned char *p = (const unsigned char *)s; p && *p; ++p)
        h = (h ^ *p) * UINT32_C(16777619);
    return h;
}

static size_t id_slot(uint32_t id, uint32_t cap) {
    return (size_t)(((uint64_t)id + 1u) * UINT64_C(0x9e3779b97f4a7c15) >> 17) & (cap - 1u);
}

static size_t name_slot(const char *s, uint32_t cap) {
    return (size_t)hash_str(s) & (cap - 1u);
}

static int u32_cmp(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a;
    uint32_t y = *(const uint32_t *)b;
    return x < y ? -1 : x > y;
}

static uint32_t sort_unique(uint32_t *v, uint32_t n) {
    if (n < 2u)
        return n;
    qsort(v, n, sizeof(uint32_t), u32_cmp);
    uint32_t k = 1u;
    for (uint32_t i = 1u; i < n; ++i)
        if (v[i] != v[k - 1u])
            v[k++] = v[i];
    return k;
}

static void entry_free(const RcHoleAlloc *a, RcHoleEntry *e) {
    hl_free(a, e->name);
    hl_free(a, e->owner);
    hl_free(a, e->kind);
    hl_free(a, e->statement);
    for (uint32_t i = 0; i < e->hint_count; ++i)
        hl_free(a, e->hints[i]);
    hl_free(a, e->hints);
    hl_free(a, e->fill_axioms);
    hl_free(a, e->fill_holes);
}

RcHoleLedger *rc_hole_ledger_new(const RcHoleAlloc *alloc) {
    RcHoleAlloc ops = {malloc, realloc, free};
    if (alloc) {
        if (alloc->alloc) ops.alloc = alloc->alloc;
        if (alloc->realloc) ops.realloc = alloc->realloc;
        if (alloc->free) ops.free = alloc->free;
    }
    RcHoleLedger *l = hl_alloc(&ops, sizeof(*l));
    if (!l)
        return NULL;
    memset(l, 0, sizeof(*l));
    l->alloc = ops;
    return l;
}

void rc_hole_ledger_free(RcHoleLedger *l) {
    if (!l)
        return;
    RcHoleAlloc ops = l->alloc;
    for (uint32_t i = 0; i < l->len; ++i)
        entry_free(&ops, &l->entries[i]);
    hl_free(&ops, l->entries);
    hl_free(&ops, l->id_slots);
    hl_free(&ops, l->name_slots);
    hl_free(&ops, l);
}

uint32_t rc_hole_ledger_len(const RcHoleLedger *l) { return l ? l->len : 0u; }
uint32_t rc_hole_ledger_open_count(const RcHoleLedger *l) { return l ? l->open_count : 0u; }
uint32_t rc_hole_ledger_filled_count(const RcHoleLedger *l) { return l ? l->filled_count : 0u; }

bool rc_hole_ledger_find_by_name_id(const RcHoleLedger *l, uint32_t name_id,
                                    uint32_t *out_hole_id) {
    if (!l || !name_id || !l->id_cap)
        return false;
    for (size_t i = id_slot(name_id, l->id_cap);; i = (i + 1u) & (l->id_cap - 1u)) {
        uint32_t v = l->id_slots[i];
        if (!v)
            return false;
        if (l->entries[v - 1u].name_id == name_id) {
            if (out_hole_id)
                *out_hole_id = v - 1u;
            return true;
        }
    }
}

bool rc_hole_ledger_find_by_name(const RcHoleLedger *l, const char *name,
                                 uint32_t *out_hole_id) {
    if (!l || !name || !l->name_cap)
        return false;
    for (size_t i = name_slot(name, l->name_cap);; i = (i + 1u) & (l->name_cap - 1u)) {
        uint32_t v = l->name_slots[i];
        if (!v)
            return false;
        if (strcmp(l->entries[v - 1u].name, name) == 0) {
            if (out_hole_id)
                *out_hole_id = v - 1u;
            return true;
        }
    }
}

static bool reserve_id_index(RcHoleLedger *l) {
    if ((l->id_len + 1u) * 2u <= l->id_cap)
        return true;
    uint32_t cap = l->id_cap ? l->id_cap * 2u : 64u;
    uint32_t *grown = hl_alloc(&l->alloc, sizeof(uint32_t) * cap);
    if (!grown)
        return false;
    memset(grown, 0, sizeof(uint32_t) * cap);
    for (uint32_t i = 0; i < l->id_cap; ++i) {
        uint32_t v = l->id_slots[i];
        if (!v)
            continue;
        size_t j = id_slot(l->entries[v - 1u].name_id, cap);
        while (grown[j])
            j = (j + 1u) & (cap - 1u);
        grown[j] = v;
    }
    hl_free(&l->alloc, l->id_slots);
    l->id_slots = grown;
    l->id_cap = cap;
    return true;
}

static bool reserve_name_index(RcHoleLedger *l) {
    if ((l->name_len + 1u) * 2u <= l->name_cap)
        return true;
    uint32_t cap = l->name_cap ? l->name_cap * 2u : 64u;
    uint32_t *grown = hl_alloc(&l->alloc, sizeof(uint32_t) * cap);
    if (!grown)
        return false;
    memset(grown, 0, sizeof(uint32_t) * cap);
    for (uint32_t i = 0; i < l->name_cap; ++i) {
        uint32_t v = l->name_slots[i];
        if (!v)
            continue;
        size_t j = name_slot(l->entries[v - 1u].name, cap);
        while (grown[j])
            j = (j + 1u) & (cap - 1u);
        grown[j] = v;
    }
    hl_free(&l->alloc, l->name_slots);
    l->name_slots = grown;
    l->name_cap = cap;
    return true;
}

/* Enter the hole at `pos` into the indexes, which have room for it. */
static void enter_index(RcHoleLedger *l, uint32_t pos) {
    const RcHoleEntry *e = &l->entries[pos];
    if (e->name_id) {
        size_t j = id_slot(e->name_id, l->id_cap);
        while (l->id_slots[j])
            j = (j + 1u) & (l->id_cap - 1u);
        l->id_slots[j] = pos + 1u;
        ++l->id_len;
    }
    size_t j = name_slot(e->name, l->name_cap);
    while (l->name_slots[j])
        j = (j + 1u) & (l->name_cap - 1u);
    l->name_slots[j] = pos + 1u;
    ++l->name_len;
}

bool rc_hole_ledger_add(RcHoleLedger *l, uint32_t name_id, const char *name,
                        const char *owner, uint32_t owner_id, uint32_t index,
                        uint64_t line, const char *kind, const char *statement,
                        const char *const *hints, uint32_t hint_count,
                        uint32_t *out_hole_id) {
    if (!l || !name || !name[0])
        return false;
    if (name_id && rc_hole_ledger_find_by_name_id(l, name_id, NULL))
        return false;
    if (rc_hole_ledger_find_by_name(l, name, NULL))
        return false;
    if (l->len == l->cap) {
        uint32_t cap = l->cap ? l->cap * 2u : 32u;
        RcHoleEntry *grown = hl_realloc(&l->alloc, l->entries, sizeof(RcHoleEntry) * cap);
        if (!grown)
            return false;
        l->entries = grown;
        l->cap = cap;
    }
    if ((name_id && !reserve_id_index(l)) || !reserve_name_index(l))
        return false;

    RcHoleEntry e;
    memset(&e, 0, sizeof(e));
    e.name_id = name_id;
    e.name = hl_strdup(&l->alloc, name);
    e.owner = hl_strdup(&l->alloc, owner);
    e.owner_id = owner_id;
    e.index = index;
    e.line = line;
    e.kind = hl_strdup(&l->alloc, kind);
    e.statement = hl_strdup(&l->alloc, statement);
    e.status = RC_HOLE_OPEN;
    if (!e.name || !e.owner || !e.kind || !e.statement) {
        entry_free(&l->alloc, &e);
        return false;
    }
    if (hint_count) {
        e.hints = hl_alloc(&l->alloc, sizeof(char *) * hint_count);
        if (!e.hints) {
            entry_free(&l->alloc, &e);
            return false;
        }
        memset(e.hints, 0, sizeof(char *) * hint_count);
        e.hint_count = hint_count;
        for (uint32_t i = 0; i < hint_count; ++i) {
            e.hints[i] = hl_strdup(&l->alloc, hints ? hints[i] : "");
            if (!e.hints[i]) {
                entry_free(&l->alloc, &e);
                return false;
            }
        }
    }

    uint32_t pos = l->len;
    l->entries[pos] = e;
    ++l->len;
    ++l->open_count;
    enter_index(l, pos);
    if (out_hole_id)
        *out_hole_id = pos;
    return true;
}

void rc_hole_ledger_truncate(RcHoleLedger *l, uint32_t len) {
    if (!l || len >= l->len)
        return;
    while (l->len > len) {
        RcHoleEntry *e = &l->entries[--l->len];
        --*(e->status == RC_HOLE_OPEN ? &l->open_count : &l->filled_count);
        entry_free(&l->alloc, e);
    }
    /* The holes that stay fit where they were, so nothing can fail here. */
    if (l->id_cap)
        memset(l->id_slots, 0, sizeof(uint32_t) * l->id_cap);
    if (l->name_cap)
        memset(l->name_slots, 0, sizeof(uint32_t) * l->name_cap);
    l->id_len = l->name_len = 0;
    for (uint32_t i = 0; i < len; ++i)
        enter_index(l, i);
}

bool rc_hole_ledger_get(const RcHoleLedger *l, uint32_t hole_id, RcHoleView *out) {
    if (!l || !out || hole_id >= l->len)
        return false;
    const RcHoleEntry *e = &l->entries[hole_id];
    *out = (RcHoleView){
        .hole_id = hole_id,
        .name_id = e->name_id,
        .name = e->name,
        .owner = e->owner,
        .owner_id = e->owner_id,
        .index = e->index,
        .line = e->line,
        .kind = e->kind,
        .statement = e->statement,
        .hints = (const char *const *)e->hints,
        .hint_count = e->hint_count,
        .status = e->status,
        .fill_axioms = e->fill_axioms,
        .fill_axiom_count = e->fill_axiom_count,
        .fill_holes = e->fill_holes,
        .fill_hole_count = e->fill_hole_count,
    };
    return true;
}

/* Check whether target_hole is reachable from start_holes through filled holes.
 * Returns -1 on allocation failure, 1 if reachable (cyclic), 0 if acyclic. */
static int reaches_hole(const RcHoleLedger *l, uint32_t target_hole,
                        const uint32_t *start_holes, uint32_t start_count) {
    if (!start_count)
        return 0;
    uint8_t *seen = hl_alloc(&l->alloc, l->len ? l->len : 1u);
    uint32_t *stack = hl_alloc(&l->alloc, sizeof(uint32_t) * (l->len ? l->len : 1u));
    if (!seen || !stack) {
        hl_free(&l->alloc, seen);
        hl_free(&l->alloc, stack);
        return -1;
    }
    memset(seen, 0, l->len);
    uint32_t sp = 0;
    int found = 0;
    for (uint32_t i = 0; i < start_count; ++i) {
        uint32_t h = start_holes[i];
        if (h == target_hole) {
            found = 1;
            break;
        }
        if (h < l->len && !seen[h]) {
            seen[h] = 1;
            stack[sp++] = h;
        }
    }
    while (!found && sp) {
        uint32_t cur = stack[--sp];
        const RcHoleEntry *e = &l->entries[cur];
        if (e->status != RC_HOLE_FILLED)
            continue;
        for (uint32_t i = 0; i < e->fill_hole_count; ++i) {
            uint32_t nxt = e->fill_holes[i];
            if (nxt == target_hole) {
                found = 1;
                break;
            }
            if (nxt < l->len && !seen[nxt]) {
                seen[nxt] = 1;
                stack[sp++] = nxt;
            }
        }
    }
    hl_free(&l->alloc, seen);
    hl_free(&l->alloc, stack);
    return found;
}

bool rc_hole_ledger_fill(RcHoleLedger *l, uint32_t hole_id,
                         const uint32_t *fill_axioms, uint32_t fill_axiom_count,
                         const uint32_t *fill_holes, uint32_t fill_hole_count) {
    if (!l || hole_id >= l->len)
        return false;
    RcHoleEntry *e = &l->entries[hole_id];
    if (e->status != RC_HOLE_OPEN)
        return false;
    for (uint32_t i = 0; i < fill_hole_count; ++i) {
        if (fill_holes[i] >= l->len)
            return false;
    }
    int cyc = reaches_hole(l, hole_id, fill_holes, fill_hole_count);
    if (cyc != 0)
        return false;

    uint32_t *ax_copy = NULL;
    uint32_t ax_len = 0;
    if (fill_axiom_count) {
        ax_copy = hl_alloc(&l->alloc, sizeof(uint32_t) * fill_axiom_count);
        if (!ax_copy)
            return false;
        memcpy(ax_copy, fill_axioms, sizeof(uint32_t) * fill_axiom_count);
        ax_len = sort_unique(ax_copy, fill_axiom_count);
    }

    uint32_t *h_copy = NULL;
    uint32_t h_len = 0;
    if (fill_hole_count) {
        h_copy = hl_alloc(&l->alloc, sizeof(uint32_t) * fill_hole_count);
        if (!h_copy) {
            hl_free(&l->alloc, ax_copy);
            return false;
        }
        memcpy(h_copy, fill_holes, sizeof(uint32_t) * fill_hole_count);
        h_len = sort_unique(h_copy, fill_hole_count);
    }

    e->fill_axioms = ax_copy;
    e->fill_axiom_count = ax_len;
    e->fill_holes = h_copy;
    e->fill_hole_count = h_len;
    e->status = RC_HOLE_FILLED;
    --l->open_count;
    ++l->filled_count;
    return true;
}

typedef struct {
    uint32_t *v;
    uint32_t len, cap;
} HlVec;

static bool hl_vec_push(const RcHoleAlloc *a, HlVec *v, uint32_t x) {
    if (v->len == v->cap) {
        uint32_t cap = v->cap ? v->cap * 2u : 16u;
        uint32_t *grown = hl_realloc(a, v->v, sizeof(uint32_t) * cap);
        if (!grown)
            return false;
        v->v = grown;
        v->cap = cap;
    }
    v->v[v->len++] = x;
    return true;
}

bool rc_hole_ledger_resolve(const RcHoleLedger *l,
                            const uint32_t *base_axioms, uint32_t base_axiom_count,
                            const uint32_t *base_holes, uint32_t base_hole_count,
                            uint32_t **out_axioms, uint32_t *out_axiom_count,
                            uint32_t **out_open_holes, uint32_t *out_open_hole_count) {
    if (!l || !out_axioms || !out_axiom_count || !out_open_holes || !out_open_hole_count)
        return false;
    *out_axioms = NULL;
    *out_axiom_count = 0;
    *out_open_holes = NULL;
    *out_open_hole_count = 0;

    HlVec ax = {0}, open = {0};
    uint8_t *seen = l->len ? hl_alloc(&l->alloc, l->len) : NULL;
    uint32_t *stack = l->len ? hl_alloc(&l->alloc, sizeof(uint32_t) * l->len) : NULL;
    if (l->len && (!seen || !stack)) {
        hl_free(&l->alloc, seen);
        hl_free(&l->alloc, stack);
        return false;
    }
    if (seen)
        memset(seen, 0, l->len);

    bool ok = true;
    for (uint32_t i = 0; ok && i < base_axiom_count; ++i)
        ok = hl_vec_push(&l->alloc, &ax, base_axioms[i]);

    uint32_t sp = 0;
    for (uint32_t i = 0; ok && i < base_hole_count; ++i) {
        uint32_t h = base_holes[i];
        if (h < l->len && !seen[h]) {
            seen[h] = 1;
            stack[sp++] = h;
        }
    }
    while (ok && sp) {
        uint32_t h = stack[--sp];
        const RcHoleEntry *e = &l->entries[h];
        if (e->status == RC_HOLE_OPEN) {
            ok = hl_vec_push(&l->alloc, &open, h);
        } else {
            for (uint32_t i = 0; ok && i < e->fill_axiom_count; ++i)
                ok = hl_vec_push(&l->alloc, &ax, e->fill_axioms[i]);
            for (uint32_t i = 0; ok && i < e->fill_hole_count; ++i) {
                uint32_t nxt = e->fill_holes[i];
                if (nxt < l->len && !seen[nxt]) {
                    seen[nxt] = 1;
                    stack[sp++] = nxt;
                }
            }
        }
    }
    hl_free(&l->alloc, seen);
    hl_free(&l->alloc, stack);
    if (!ok) {
        hl_free(&l->alloc, ax.v);
        hl_free(&l->alloc, open.v);
        return false;
    }
    ax.len = sort_unique(ax.v, ax.len);
    open.len = sort_unique(open.v, open.len);
    *out_axioms = ax.v;
    *out_axiom_count = ax.len;
    *out_open_holes = open.v;
    *out_open_hole_count = open.len;
    return true;
}

void rc_hole_ledger_free_buf(const RcHoleLedger *l, void *buf) {
    if (l && buf)
        hl_free(&l->alloc, buf);
}
