#ifndef RC_TCALC_MILLER_H
#define RC_TCALC_MILLER_H

#include "rc_tcalc_binder.h"

typedef struct {
    uint64_t key;
    TbTerm result;
} TbMillerEntry;

typedef struct {
    const TbTerm *images;
    uint32_t width;
    TbMillerEntry *entries;
    size_t count, capacity;
} TbMillerSubstitution;

static inline size_t tb_miller_slot(const TbMillerSubstitution *subst, uint64_t key) {
    size_t mask = subst->capacity - 1u;
    size_t slot = tb_mix32((uint32_t)key ^ tb_mix32((uint32_t)(key >> 32))) & mask;
    while (subst->entries[slot].key && subst->entries[slot].key != key)
        slot = (slot + 1u) & mask;
    return slot;
}

TB_FN void tb_miller_grow(TbMillerSubstitution *subst, const TbMillerEntry *local) {
    size_t previous_capacity = subst->capacity;
    if (previous_capacity > SIZE_MAX / 2u / sizeof(*subst->entries)) tb_oom();
    TbMillerEntry *previous = subst->entries;
    subst->capacity *= 2u;
    subst->entries = calloc(subst->capacity, sizeof(*subst->entries));
    if (!subst->entries) tb_oom();
    for (size_t i = 0u; i < previous_capacity; ++i)
        if (previous[i].key)
            subst->entries[tb_miller_slot(subst, previous[i].key)] = previous[i];
    if (previous != local) free(previous);
}

/* The vector is indexed innermost first. An empty image refuses that
 * occurrence. New binders leave their own slots untouched and lift the
 * images of outer slots. The memo belongs to this one substitution. */
TB_FN TbTerm tb_miller_substitute_at(TbStore *store, TbMillerSubstitution *subst,
                                    const TbMillerEntry *local, TbTerm term, uint32_t depth) {
    uint16_t bound = tb_bvar_bound(store, term);
    if (bound != TB_BB_SAT && bound <= depth) return term;
    if (TB_IS_BVAR(term)) {
        uint32_t slot = TB_BVAR_VAL(term) - depth;
        if (slot >= subst->width || !subst->images[slot]) return TB_NONE;
        return tb_lift(store, subst->images[slot], 0u, depth);
    }

    uint64_t key = ((uint64_t)depth << 32) | term;
    size_t slot = tb_miller_slot(subst, key);
    if (subst->entries[slot].key) return subst->entries[slot].result;
    uint16_t tag = store->nodes[term].tag;
    uint8_t arity = store->nodes[term].arity;
    uint8_t flags = store->nodes[term].flags;
    uint16_t head = store->nodes[term].ap_head;
    uint32_t nested = depth + (tag == TB_TAG_LAM);
    TbTerm small[16];
    TbTerm *fields = arity <= 16u ? small : malloc((size_t)arity * sizeof(*fields));
    if (!fields) tb_oom();
    TbTerm result = term;
    bool changed = false;
    for (uint32_t i = 0u; i < arity; ++i) {
        TbTerm old = tb_kid(store, term, i);
        fields[i] = tb_miller_substitute_at(store, subst, local, old, nested);
        if (!fields[i]) {
            result = TB_NONE;
            break;
        }
        changed |= fields[i] != old;
    }
    if (result && changed) result = tb_intern(store, tag, arity, flags, head, fields);
    if (fields != small) free(fields);

    if (subst->count == subst->capacity / 2u) tb_miller_grow(subst, local);
    subst->entries[tb_miller_slot(subst, key)] = (TbMillerEntry){key, result};
    ++subst->count;
    return result;
}

/* The same operation implements the inverse spine at a match and the
 * forward substitution at a use. A full identity spine shares its input
 * after checking its available scope. */
TB_FN TbTerm tb_miller_substitute(TbStore *store, TbTerm term, uint32_t width, const TbTerm *images) {
    if (tb_is_closed(store, term)) return term;
    bool identity = true;
    for (uint32_t i = 0u; i < width && identity; ++i)
        identity = images[i] == TB_BVAR(i);
    if (identity) return tb_scan_closed(store, term, width) ? term : TB_NONE;
    TbMillerEntry local[16] = {0};
    TbMillerSubstitution subst = {.images = images, .width = width, .entries = local, .capacity = 16u};
    TbTerm result = tb_miller_substitute_at(store, &subst, local, term, 0u);
    if (subst.entries != local) free(subst.entries);
    return result;
}

static inline TbTerm tb_miller_lambdas(TbStore *store, TbTerm body, uint32_t arity) {
    for (uint32_t i = 0u; i < arity; ++i)
        body = tb_mk_lam(store, body);
    return body;
}

/* Opened names are in lexical order. The innermost binder closes first. */
static inline TbTerm tb_miller_close(TbStore *store, TbTerm subject, uint32_t count,
                                    const TbTerm *names) {
    for (uint32_t i = count; subject && i > 0u; --i)
        subject = tb_close_lam(store, names[i - 1u], subject);
    return subject;
}

#endif
