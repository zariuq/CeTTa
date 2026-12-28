#ifndef CETTA_PETTA_PLACES_H
#define CETTA_PETTA_PLACES_H

#include "atom.h"
#include "symbol.h"
#include "petta_semantics.h"
#include "../native/mam/cetta_mam_place_env.h"
#include <stdatomic.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/*
 * Shared PeTTa/HE lexical place templates and in-flight place closures over
 * `CettaMamPlaceEnv` (`native/mam/cetta_mam_place_env.h`).
 *
 * Static compiled template (O(1) per lambda occurrence, zero ATOM_VARs):
 *   Non-nullary: (Lam (TAG_IDENTITY id) (TAG_PLACE_TEMPLATE flags params locals captures body))
 *   Nullary:     (TAG_NULLARY id (TAG_PLACE_TEMPLATE flags () locals captures body))
 * where every bound/captured variable occurrence inside `body` is a closed
 * 2-element slot reference `(TAG_PLACE_SLOT slot_int)` (`slot_int >= 0`), and
 * `params`, `locals`, `captures` are expressions of `GV_INT` slot indices.
 *
 * Outer non-lambda captures at depth 0 use the existing canonical partial
 * carrier `(TAG_PARTIAL template ($k0 ...))` so equation freshening, live
 * logic-variable sharing, and observers stay unchanged.
 *
 * In-flight place closure (strictly local to one `PettaMachineImpl`, never
 * escapes any boundary without recursive freezing):
 *   (TAG_PARTIAL template (TAG_PLACE_CLOSURE owner_id_int scope_id_int applied_0 ...))
 * `owner_id_int` is a monotonic per-machine incarnation ID; `scope_id_int` is
 * a `CettaMamPlaceScope` inside that machine's `CettaMamPlaceEnv`.
 */

enum {
    PETTA_PLACE_TEMPLATE_HAS_CAPTURES = 1 << 0,
    PETTA_PLACE_TEMPLATE_CAPTURES_COMPUTED = 1 << 1,
    PETTA_PLACE_MAX_WALK_DEPTH = 4096u,
};

typedef struct {
    Atom *identity_token; /* int or string inside (TAG_IDENTITY id) or TAG_NULLARY */
    Atom *descriptor;     /* 6-elem (TAG_IDENTITY flags params locals captures body) */
    int64_t flags;
    Atom *params;         /* expr of GV_INT slot indices */
    Atom *locals;         /* expr of GV_INT slot indices */
    Atom *captures;       /* expr of GV_INT slot indices (valid iff CAPTURES_COMPUTED) */
    Atom *body;
    bool nullary;
} PettaPlaceTemplateView;

typedef struct {
    Atom *template_atom;
    uint64_t owner_id;
    CettaMamPlaceScope scope;
    Atom *const *applied;
    CettaExprLen applied_len;
} PettaPlaceClosureView;

typedef struct {
    CettaMamPlaceEnv env;
    uint64_t owner_id;
    bool has_live_pclosure;
} PettaPlaceState;

static _Atomic uint64_t g_petta_place_owner_seq = 0u;

static inline void petta_place_state_init(PettaPlaceState *st) {
    if (!st)
        return;
    memset(st, 0, sizeof(*st));
    st->env.index_names = true;
    st->owner_id = atomic_fetch_add_explicit(&g_petta_place_owner_seq, 1u,
                                             memory_order_relaxed) + 1u;
}

static inline void petta_place_state_free(PettaPlaceState *st) {
    if (!st)
        return;
    cetta_mam_place_env_free(&st->env);
    st->owner_id = 0u;
    st->has_live_pclosure = false;
}

static inline void petta_place_state_reset(PettaPlaceState *st) {
    if (!st)
        return;
    cetta_mam_place_env_reset(&st->env);
    st->owner_id = atomic_fetch_add_explicit(&g_petta_place_owner_seq, 1u,
                                             memory_order_relaxed) + 1u;
    st->has_live_pclosure = false;
}

static inline void petta_place_state_rewind(
        PettaPlaceState *st, uint64_t saved_base,
        uint32_t saved_used, bool saved_has_pclosure) {
    if (!st || st->env.base != saved_base || st->env.used <= saved_used)
        return;
    CettaMamPlaceEnv *env = &st->env;
    while (env->used > saved_used) {
        uint32_t row = env->used--;
        if (env->names) {
            uint32_t bucket = cetta_mam_place_bucket(
                env->frames[row - 1u].key, env->capacity);
            if (env->names[bucket].bucket == row)
                env->names[bucket].bucket = env->names[row - 1u].previous;
        }
    }
    st->has_live_pclosure = saved_has_pclosure;
}

static inline bool petta_place_state_extend(
        PettaPlaceState *st, CettaMamPlaceScope outer,
        uint64_t slot, Atom *value, CettaMamPlaceScope *out) {
    if (!st || !value || !out)
        return false;
    CettaMamPlace place = {.syntax = (uintptr_t)value};
    return cetta_mam_place_extend(&st->env, outer, slot, place, out);
}

static inline bool petta_place_state_lookup(
        const PettaPlaceState *st, CettaMamPlaceScope scope,
        uint64_t slot, Atom **out) {
    if (!st || !scope || !out)
        return false;
    CettaMamPlace place = {0};
    if (cetta_mam_place_lookup(&st->env, scope, slot, &place) != CETTA_MAM_PLACE_BOUND)
        return false;
    *out = (Atom *)(uintptr_t)place.syntax;
    return *out != NULL;
}

static inline bool petta_place_slot_ref_view(const Atom *atom, uint64_t *slot_out) {
    if (!atom || atom->kind != ATOM_EXPR || atom->expr.len != 2u ||
        !atom_is_internal_tag(atom->expr.elems[0],
                              CETTA_INTERNAL_TAG_PETTA_PLACE_SLOT))
        return false;
    const Atom *idx = atom->expr.elems[1];
    if (!idx || idx->kind != ATOM_GROUNDED ||
        idx->ground.gkind != GV_INT || idx->ground.ival < 0)
        return false;
    if (slot_out)
        *slot_out = (uint64_t)idx->ground.ival;
    return true;
}

static inline Atom *petta_place_slot_ref_make(Arena *arena, uint64_t slot) {
    if (!arena || slot > (uint64_t)INT64_MAX)
        return NULL;
    Atom *tag = atom_internal_tag(arena, CETTA_INTERNAL_TAG_PETTA_PLACE_SLOT);
    Atom *num = atom_int(arena, (int64_t)slot);
    return tag && num ? atom_expr2(arena, tag, num) : NULL;
}

static inline bool petta_place_descriptor_view(
        const Atom *desc, PettaPlaceTemplateView *out) {
    if (!desc || desc->kind != ATOM_EXPR || desc->expr.len != 6u ||
        !atom_is_internal_tag(desc->expr.elems[0],
                              CETTA_INTERNAL_TAG_PETTA_PLACE_TEMPLATE))
        return false;
    const Atom *flags = desc->expr.elems[1];
    const Atom *params = desc->expr.elems[2];
    const Atom *locals = desc->expr.elems[3];
    const Atom *captures = desc->expr.elems[4];
    Atom *body = desc->expr.elems[5];
    if (!flags || flags->kind != ATOM_GROUNDED || flags->ground.gkind != GV_INT ||
        !params || params->kind != ATOM_EXPR ||
        !locals || locals->kind != ATOM_EXPR ||
        !captures || captures->kind != ATOM_EXPR ||
        !body)
        return false;
    if (out) {
        out->descriptor = (Atom *)desc;
        out->flags = flags->ground.ival;
        out->params = (Atom *)params;
        out->locals = (Atom *)locals;
        out->captures = (Atom *)captures;
        out->body = body;
    }
    return true;
}

static inline bool petta_place_template_view(
        const Atom *callable, PettaPlaceTemplateView *out) {
    if (!callable || callable->kind != ATOM_EXPR || callable->expr.len != 3u)
        return false;
    Atom *body = NULL;
    bool nullary = false;
    Atom *id_token = NULL;
    if (petta_semantics_lambda_body(callable, &body)) {
        id_token = callable->expr.elems[1]->expr.elems[1];
    } else if (petta_semantics_nullary_lambda_body(callable, &body)) {
        id_token = callable->expr.elems[1];
        nullary = true;
    } else {
        return false;
    }
    PettaPlaceTemplateView view = {0};
    if (!petta_place_descriptor_view(body, &view))
        return false;
    view.identity_token = id_token;
    view.nullary = nullary;
    if (out)
        *out = view;
    return true;
}

static inline Atom *petta_place_template_make(
        Arena *arena, Atom *identity_token, int64_t flags,
        Atom *params, Atom *locals, Atom *captures, Atom *body, bool nullary) {
    if (!arena || !identity_token || !params || !locals || !captures || !body)
        return NULL;
    Atom *tag = atom_internal_tag(arena, CETTA_INTERNAL_TAG_PETTA_PLACE_TEMPLATE);
    Atom *fl = atom_int(arena, flags);
    if (!tag || !fl)
        return NULL;
    Atom *elems[6] = {tag, fl, params, locals, captures, body};
    Atom *desc = atom_expr(arena, elems, 6u);
    if (!desc)
        return NULL;
    return nullary
        ? petta_semantics_nullary_lambda_value(arena, identity_token, desc)
        : petta_semantics_lambda_value(arena, identity_token, desc);
}

static inline bool petta_place_closure_view(
        const Atom *atom, PettaPlaceClosureView *out) {
    Atom *base = NULL;
    Atom *bound = NULL;
    if (!petta_semantics_partial_view(atom, &base, &bound))
        return false;
    if (bound->expr.len < 3u ||
        !atom_is_internal_tag(bound->expr.elems[0],
                              CETTA_INTERNAL_TAG_PETTA_PLACE_CLOSURE))
        return false;
    const Atom *owner = bound->expr.elems[1];
    const Atom *scope = bound->expr.elems[2];
    if (!owner || owner->kind != ATOM_GROUNDED || owner->ground.gkind != GV_INT ||
        owner->ground.ival <= 0 ||
        !scope || scope->kind != ATOM_GROUNDED || scope->ground.gkind != GV_INT ||
        scope->ground.ival < 0)
        return false;
    if (out) {
        out->template_atom = base;
        out->owner_id = (uint64_t)owner->ground.ival;
        out->scope = (CettaMamPlaceScope)(uint64_t)scope->ground.ival;
        out->applied = bound->expr.len > 3u ? bound->expr.elems + 3u : NULL;
        out->applied_len = bound->expr.len - 3u;
    }
    return true;
}

static inline Atom *petta_place_closure_make(
        Arena *arena, Atom *template_atom, uint64_t owner_id,
        CettaMamPlaceScope scope, Atom *const *applied, CettaExprLen applied_len) {
    if (!arena || !template_atom || owner_id == 0u ||
        owner_id > (uint64_t)INT64_MAX || scope > (uint64_t)INT64_MAX ||
        (applied_len > 0u && !applied) ||
        applied_len > (CettaExprLen)(SIZE_MAX / sizeof(Atom *)) - 3u)
        return NULL;
    Atom *inline_args[11];
    CettaExprLen total = 3u + applied_len;
    Atom **args = total <= 11u ? inline_args
        : arena_alloc(arena, sizeof(*args) * (size_t)total);
    if (!args)
        return NULL;
    args[0] = atom_internal_tag(arena, CETTA_INTERNAL_TAG_PETTA_PLACE_CLOSURE);
    args[1] = atom_int(arena, (int64_t)owner_id);
    args[2] = atom_int(arena, (int64_t)scope);
    if (!args[0] || !args[1] || !args[2])
        return NULL;
    for (CettaExprLen i = 0u; i < applied_len; i++)
        args[3u + i] = applied[i];
    return petta_semantics_partial_value(arena, template_atom, args, total);
}

static inline bool petta_atom_may_have_place_closure(const Atom *atom) {
    if (!atom || atom->kind != ATOM_EXPR)
        return false;
    if ((atom->structural_facts & ATOM_STRUCTURAL_FACTS_VALID) != 0u &&
        (atom->structural_facts & ATOM_STRUCTURAL_HAS_PETTA_NONLIST) == 0u)
        return false;
    return true;
}

/* ── On-demand free-slot capture collection for a PlaceTemplate ────────── */

typedef struct {
    uint64_t *items;
    size_t len;
    size_t cap;
    /* Open-addressing hash set for O(1) membership when len > 8. */
    uint64_t *ht_keys;
    uint8_t *ht_used;
    size_t ht_cap;
} PettaPlaceSlotSet;

static inline void petta_place_slot_set_free(PettaPlaceSlotSet *s) {
    if (!s)
        return;
    free(s->items);
    free(s->ht_keys);
    free(s->ht_used);
    memset(s, 0, sizeof(*s));
}

static inline uint64_t petta_place_slot_hash(uint64_t k) {
    k ^= k >> 30;
    k *= UINT64_C(0xbf58476d1ce4e5b9);
    k ^= k >> 27;
    k *= UINT64_C(0x94d049bb133111eb);
    return k ^ (k >> 31);
}

static inline bool petta_place_slot_set_has(const PettaPlaceSlotSet *s, uint64_t slot) {
    if (s->ht_cap) {
        size_t mask = s->ht_cap - 1u;
        size_t idx = (size_t)petta_place_slot_hash(slot) & mask;
        while (s->ht_used[idx]) {
            if (s->ht_keys[idx] == slot)
                return true;
            idx = (idx + 1u) & mask;
        }
        return false;
    }
    for (size_t i = 0u; i < s->len; i++) {
        if (s->items[i] == slot)
            return true;
    }
    return false;
}

static inline bool petta_place_slot_set_rehash(PettaPlaceSlotSet *s, size_t new_cap) {
    uint64_t *keys = malloc(new_cap * sizeof(*keys));
    uint8_t *used = calloc(new_cap, sizeof(*used));
    if (!keys || !used) {
        free(keys);
        free(used);
        return false;
    }
    size_t mask = new_cap - 1u;
    for (size_t i = 0u; i < s->len; i++) {
        uint64_t k = s->items[i];
        size_t idx = (size_t)petta_place_slot_hash(k) & mask;
        while (used[idx])
            idx = (idx + 1u) & mask;
        keys[idx] = k;
        used[idx] = 1u;
    }
    free(s->ht_keys);
    free(s->ht_used);
    s->ht_keys = keys;
    s->ht_used = used;
    s->ht_cap = new_cap;
    return true;
}

static inline bool petta_place_slot_set_add(PettaPlaceSlotSet *s, uint64_t slot) {
    if (petta_place_slot_set_has(s, slot))
        return true;
    if (s->len == s->cap) {
        size_t next = s->cap ? s->cap * 2u : 16u;
        if (next <= s->cap || next > SIZE_MAX / sizeof(*s->items))
            return false;
        uint64_t *items = realloc(s->items, next * sizeof(*items));
        if (!items)
            return false;
        s->items = items;
        s->cap = next;
    }
    s->items[s->len++] = slot;
    if (s->ht_cap) {
        if ((s->len + 1u) * 10u > s->ht_cap * 7u)
            return petta_place_slot_set_rehash(s, s->ht_cap * 2u);
        size_t mask = s->ht_cap - 1u;
        size_t idx = (size_t)petta_place_slot_hash(slot) & mask;
        while (s->ht_used[idx])
            idx = (idx + 1u) & mask;
        s->ht_keys[idx] = slot;
        s->ht_used[idx] = 1u;
    } else if (s->len > 8u) {
        return petta_place_slot_set_rehash(s, 32u);
    }
    return true;
}

/* Push all GV_INT slot indices from `list_expr` onto `bound` stack. */
static inline bool petta_place_bound_push_expr(
        uint64_t **stack, size_t *len, size_t *cap, const Atom *list_expr) {
    if (!list_expr || list_expr->kind != ATOM_EXPR || list_expr->expr.len == 0u)
        return true;
    size_t need = *len + (size_t)list_expr->expr.len;
    if (need < *len)
        return false;
    if (need > *cap) {
        size_t next = *cap ? *cap : 16u;
        while (next < need) {
            if (next > SIZE_MAX / (2u * sizeof(**stack)))
                return false;
            next *= 2u;
        }
        uint64_t *grown = realloc(*stack, next * sizeof(*grown));
        if (!grown)
            return false;
        *stack = grown;
        *cap = next;
    }
    for (CettaExprIndex i = 0u; i < list_expr->expr.len; i++) {
        const Atom *el = list_expr->expr.elems[i];
        if (!el || el->kind != ATOM_GROUNDED || el->ground.gkind != GV_INT ||
            el->ground.ival < 0)
            return false;
        (*stack)[(*len)++] = (uint64_t)el->ground.ival;
    }
    return true;
}

static inline bool petta_place_bound_contains(
        const uint64_t *stack, size_t len, uint64_t slot) {
    for (size_t i = 0u; i < len; i++) {
        if (stack[i] == slot)
            return true;
    }
    return false;
}

static inline bool petta_place_collect_free_slots_rec(
        const Atom *atom, uint64_t **bound, size_t *bound_len, size_t *bound_cap,
        PettaPlaceSlotSet *free_slots, uint32_t depth) {
    if (!atom || depth > PETTA_PLACE_MAX_WALK_DEPTH)
        return false;
    if (atom->kind != ATOM_EXPR)
        return true;
    uint64_t slot = 0u;
    if (petta_place_slot_ref_view(atom, &slot)) {
        if (!petta_place_bound_contains(*bound, *bound_len, slot))
            return petta_place_slot_set_add(free_slots, slot);
        return true;
    }
    PettaPlaceTemplateView tv;
    if (petta_place_template_view(atom, &tv)) {
        if ((tv.flags & PETTA_PLACE_TEMPLATE_HAS_CAPTURES) == 0)
            return true;
        if ((tv.flags & PETTA_PLACE_TEMPLATE_CAPTURES_COMPUTED) != 0) {
            for (CettaExprIndex i = 0u; i < tv.captures->expr.len; i++) {
                const Atom *el = tv.captures->expr.elems[i];
                if (!el || el->kind != ATOM_GROUNDED ||
                    el->ground.gkind != GV_INT || el->ground.ival < 0)
                    return false;
                uint64_t cs = (uint64_t)el->ground.ival;
                if (!petta_place_bound_contains(*bound, *bound_len, cs) &&
                    !petta_place_slot_set_add(free_slots, cs))
                    return false;
            }
            return true;
        }
        size_t mark = *bound_len;
        bool ok = petta_place_bound_push_expr(bound, bound_len, bound_cap, tv.params) &&
                  petta_place_bound_push_expr(bound, bound_len, bound_cap, tv.locals) &&
                  petta_place_collect_free_slots_rec(tv.body, bound, bound_len, bound_cap,
                                                     free_slots, depth + 1u);
        *bound_len = mark;
        return ok;
    }
    if (petta_semantics_lambda_body(atom, NULL) ||
        petta_semantics_nullary_lambda_body(atom, NULL))
        return true;
    Atom *pbase = NULL;
    Atom *pbound = NULL;
    if (petta_semantics_partial_view(atom, &pbase, &pbound)) {
        return petta_place_collect_free_slots_rec(
            pbound, bound, bound_len, bound_cap, free_slots, depth + 1u);
    }
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
        if (!petta_place_collect_free_slots_rec(atom->expr.elems[i], bound,
                                                bound_len, bound_cap,
                                                free_slots, depth + 1u))
            return false;
    }
    return true;
}

/* Compute exact ordered free-capture slots for a PlaceTemplate (on demand). */
static inline bool petta_place_template_collect_captures(
        const PettaPlaceTemplateView *tv, PettaPlaceSlotSet *out) {
    memset(out, 0, sizeof(*out));
    if (!tv)
        return false;
    if ((tv->flags & PETTA_PLACE_TEMPLATE_HAS_CAPTURES) == 0)
        return true;
    if ((tv->flags & PETTA_PLACE_TEMPLATE_CAPTURES_COMPUTED) != 0) {
        for (CettaExprIndex i = 0u; i < tv->captures->expr.len; i++) {
            const Atom *el = tv->captures->expr.elems[i];
            if (!el || el->kind != ATOM_GROUNDED ||
                el->ground.gkind != GV_INT || el->ground.ival < 0 ||
                !petta_place_slot_set_add(out, (uint64_t)el->ground.ival)) {
                petta_place_slot_set_free(out);
                return false;
            }
        }
        return true;
    }
    uint64_t *bound = NULL;
    size_t bound_len = 0u, bound_cap = 0u;
    bool ok = petta_place_bound_push_expr(&bound, &bound_len, &bound_cap, tv->params) &&
              petta_place_bound_push_expr(&bound, &bound_len, &bound_cap, tv->locals) &&
              petta_place_collect_free_slots_rec(tv->body, &bound, &bound_len,
                                                 &bound_cap, out, 0u);
    free(bound);
    if (!ok)
        petta_place_slot_set_free(out);
    return ok;
}

static inline Atom *petta_place_template_with_captures(
        Arena *arena, Atom *callable, PettaPlaceTemplateView *view_out) {
    PettaPlaceTemplateView tv;
    if (!arena || !petta_place_template_view(callable, &tv))
        return NULL;
    if ((tv.flags & PETTA_PLACE_TEMPLATE_CAPTURES_COMPUTED) != 0) {
        if (view_out)
            *view_out = tv;
        return callable;
    }
    PettaPlaceSlotSet caps;
    if (!petta_place_template_collect_captures(&tv, &caps))
        return NULL;
    Atom **items = caps.len
        ? arena_alloc(arena, sizeof(*items) * caps.len) : NULL;
    if (caps.len && !items) {
        petta_place_slot_set_free(&caps);
        return NULL;
    }
    for (size_t i = 0u; i < caps.len; i++) {
        items[i] = atom_int(arena, (int64_t)caps.items[i]);
        if (!items[i]) {
            petta_place_slot_set_free(&caps);
            return NULL;
        }
    }
    Atom *cap_expr = atom_expr(arena, items, (CettaExprLen)caps.len);
    petta_place_slot_set_free(&caps);
    if (!cap_expr)
        return NULL;
    int64_t new_flags = (cap_expr->expr.len > 0u ? PETTA_PLACE_TEMPLATE_HAS_CAPTURES : 0) |
                        PETTA_PLACE_TEMPLATE_CAPTURES_COMPUTED;
    Atom *projected = petta_place_template_make(
        arena, tv.identity_token, new_flags,
        tv.params, tv.locals, cap_expr, tv.body, tv.nullary);
    if (projected && view_out)
        (void)petta_place_template_view(projected, view_out);
    return projected;
}

static inline bool petta_place_template_arity(const Atom *callable, CettaExprLen *arity) {
    PettaPlaceTemplateView tv;
    if (!petta_place_template_view(callable, &tv))
        return false;
    CettaExprLen ncap = 0u;
    if ((tv.flags & PETTA_PLACE_TEMPLATE_HAS_CAPTURES) == 0) {
        ncap = 0u;
    } else if ((tv.flags & PETTA_PLACE_TEMPLATE_CAPTURES_COMPUTED) != 0) {
        ncap = tv.captures->expr.len;
    } else {
        PettaPlaceSlotSet caps;
        if (!petta_place_template_collect_captures(&tv, &caps))
            return false;
        ncap = (CettaExprLen)caps.len;
        petta_place_slot_set_free(&caps);
    }
    CettaExprLen total = ncap + tv.params->expr.len;
    if (total == 0u)
        return false;
    if (arity)
        *arity = total;
    return true;
}

/* ── Slot substitution for opening a PlaceTemplate into ordinary Atom syntax ──
 * Used by cetta_petta_open_callable(_parameters) for OEM, native_fold, and
 * eval.c fallback.  Never descends into inner PlaceTemplates unless they
 * capture an active slot, in which case they become canonical partial values
 * `(TAG_PARTIAL inner_projected (substituted_captures...))`. */

typedef struct {
    uint64_t slot;
    Atom *value;
} PettaPlaceSlotBinding;

typedef struct {
    const PettaPlaceSlotBinding *items;
    size_t len;
} PettaPlaceSlotSubst;

static inline Atom *petta_place_slot_subst_lookup(
        const PettaPlaceSlotSubst *subst, uint64_t slot) {
    for (size_t i = 0u; i < subst->len; i++) {
        if (subst->items[i].slot == slot)
            return subst->items[i].value;
    }
    return NULL;
}

static inline Atom *petta_place_subst_slots_rec(
        Arena *arena, Atom *atom, const PettaPlaceSlotSubst *subst, uint32_t depth) {
    if (!atom || depth > PETTA_PLACE_MAX_WALK_DEPTH)
        return NULL;
    if (atom->kind != ATOM_EXPR)
        return atom;
    uint64_t slot = 0u;
    if (petta_place_slot_ref_view(atom, &slot)) {
        Atom *rep = petta_place_slot_subst_lookup(subst, slot);
        return rep ? rep : atom;
    }
    PettaPlaceTemplateView tv;
    if (petta_place_template_view(atom, &tv)) {
        if ((tv.flags & PETTA_PLACE_TEMPLATE_HAS_CAPTURES) == 0)
            return atom;
        PettaPlaceTemplateView ptv;
        Atom *projected = petta_place_template_with_captures(arena, atom, &ptv);
        if (!projected)
            return NULL;
        CettaExprLen ncap = ptv.captures->expr.len;
        if (ncap == 0u)
            return projected;
        /* Check if every capture slot of this inner lambda is bound in subst;
         * if all are bound, emit canonical `(TAG_PARTIAL projected (vals...))`.
         * If only a subset is bound (partial opening), leave unbound ones as
         * slot refs in the partial arg vector so the next opening replaces them. */
        Atom **vals = arena_alloc(arena, sizeof(*vals) * (size_t)ncap);
        if (!vals)
            return NULL;
        for (CettaExprLen i = 0u; i < ncap; i++) {
            uint64_t cs = (uint64_t)ptv.captures->expr.elems[i]->ground.ival;
            Atom *rep = petta_place_slot_subst_lookup(subst, cs);
            vals[i] = rep ? rep : petta_place_slot_ref_make(arena, cs);
            if (!vals[i])
                return NULL;
        }
        return petta_semantics_partial_value(arena, projected, vals, ncap);
    }
    if (petta_semantics_lambda_body(atom, NULL) ||
        petta_semantics_nullary_lambda_body(atom, NULL))
        return atom;
    Atom *pbase = NULL;
    Atom *pbound = NULL;
    if (petta_semantics_partial_view(atom, &pbase, &pbound)) {
        Atom *new_bound = petta_place_subst_slots_rec(
            arena, pbound, subst, depth + 1u);
        if (!new_bound)
            return NULL;
        if (new_bound == pbound)
            return atom;
        Atom **elems = arena_alloc(
            arena, sizeof(*elems) * (size_t)atom->expr.len);
        if (!elems)
            return NULL;
        memcpy(elems, atom->expr.elems,
               sizeof(*elems) * (size_t)atom->expr.len);
        elems[2] = new_bound;
        return atom_expr(arena, elems, atom->expr.len);
    }
    Atom **elems = NULL;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
        Atom *ch = atom->expr.elems[i];
        Atom *rep = petta_place_subst_slots_rec(arena, ch, subst, depth + 1u);
        if (!rep)
            return NULL;
        if (rep != ch) {
            if (!elems) {
                elems = arena_alloc(arena, sizeof(*elems) * (size_t)atom->expr.len);
                if (!elems)
                    return NULL;
                memcpy(elems, atom->expr.elems, sizeof(*elems) * (size_t)atom->expr.len);
            }
            elems[i] = rep;
        }
    }
    return elems ? atom_expr(arena, elems, atom->expr.len) : atom;
}

static inline Atom *petta_place_template_open(
        Arena *arena, Atom *callable, Atom *const *parameters, CettaExprLen count) {
    if (!arena || !callable || (count && !parameters))
        return NULL;
    if (!count)
        return callable;
    PettaPlaceTemplateView tv;
    Atom *projected = petta_place_template_with_captures(arena, callable, &tv);
    if (!projected)
        return NULL;
    CettaExprLen ncap = tv.captures->expr.len;
    CettaExprLen npar = tv.params->expr.len;
    CettaExprLen total = ncap + npar;
    if (count > total)
        return NULL;
    CettaExprLen nloc = (count == total) ? tv.locals->expr.len : 0u;
    size_t bind_len = (size_t)count + (size_t)nloc;
    PettaPlaceSlotBinding inline_binds[16];
    PettaPlaceSlotBinding *binds = bind_len <= 16u ? inline_binds
        : malloc(bind_len * sizeof(*binds));
    if (bind_len && !binds)
        return NULL;
    for (CettaExprLen i = 0u; i < count; i++) {
        const Atom *slot_atom = i < ncap
            ? tv.captures->expr.elems[i]
            : tv.params->expr.elems[i - ncap];
        binds[i] = (PettaPlaceSlotBinding){
            .slot = (uint64_t)slot_atom->ground.ival,
            .value = parameters[i],
        };
    }
    Atom **local_vars = NULL;
    if (nloc > 0u) {
        local_vars = arena_alloc(arena, sizeof(*local_vars) * (size_t)nloc);
        if (!local_vars) {
            if (binds != inline_binds) free(binds);
            return NULL;
        }
        for (CettaExprLen i = 0u; i < nloc; i++) {
            local_vars[i] = atom_var_with_id(arena, "$__pl", fresh_var_id());
            if (!local_vars[i]) {
                if (binds != inline_binds) free(binds);
                return NULL;
            }
            binds[count + i] = (PettaPlaceSlotBinding){
                .slot = (uint64_t)tv.locals->expr.elems[i]->ground.ival,
                .value = local_vars[i],
            };
        }
    }
    PettaPlaceSlotSubst subst = {.items = binds, .len = bind_len};
    Atom *opened = petta_place_subst_slots_rec(arena, tv.body, &subst, 0u);
    if (binds != inline_binds)
        free(binds);
    if (!opened)
        return NULL;
    if (count == total) {
        if (nloc > 0u) {
            Atom *lvars = atom_expr(arena, local_vars, nloc);
            opened = lvars
                ? atom_expr3(arena, atom_symbol_id(arena, g_builtin_syms.sealed_text),
                             lvars, opened)
                : NULL;
        }
        return opened;
    }
    /* Partial opening (e.g. native_fold.c opening 1 param at a time on a 2-param
     * closed lambda): preserve the same identity with remaining params/captures. */
    CettaExprLen rem_cap = count < ncap ? ncap - count : 0u;
    CettaExprLen rem_par = count < ncap ? npar : total - count;
    Atom *new_caps = rem_cap
        ? atom_expr(arena, tv.captures->expr.elems + count, rem_cap)
        : atom_expr(arena, NULL, 0u);
    Atom *new_pars = rem_par
        ? atom_expr(arena, tv.params->expr.elems + (count > ncap ? count - ncap : 0u), rem_par)
        : atom_expr(arena, NULL, 0u);
    if (!new_caps || !new_pars)
        return NULL;
    int64_t new_flags = (rem_cap > 0u ? PETTA_PLACE_TEMPLATE_HAS_CAPTURES : 0) |
                        PETTA_PLACE_TEMPLATE_CAPTURES_COMPUTED;
    return petta_place_template_make(arena, tv.identity_token, new_flags,
                                     new_pars, tv.locals, new_caps, opened,
                                     rem_par == 0u && tv.nullary);
}

static inline Atom *petta_place_template_open_nullary(
        Arena *arena, Atom *callable) {
    PettaPlaceTemplateView tv;
    if (!arena || !petta_place_template_view(callable, &tv) ||
        !tv.nullary || tv.params->expr.len != 0u)
        return NULL;
    CettaExprLen nloc = tv.locals->expr.len;
    if (nloc == 0u)
        return tv.body;
    PettaPlaceSlotBinding inline_binds[16];
    PettaPlaceSlotBinding *binds = nloc <= 16u ? inline_binds
        : malloc((size_t)nloc * sizeof(*binds));
    Atom **local_vars = arena_alloc(arena, sizeof(*local_vars) * (size_t)nloc);
    if (!binds || !local_vars) {
        if (binds && binds != inline_binds) free(binds);
        return NULL;
    }
    for (CettaExprLen i = 0u; i < nloc; i++) {
        local_vars[i] = atom_var_with_id(arena, "$__pl", fresh_var_id());
        if (!local_vars[i]) {
            if (binds != inline_binds) free(binds);
            return NULL;
        }
        binds[i] = (PettaPlaceSlotBinding){
            .slot = (uint64_t)tv.locals->expr.elems[i]->ground.ival,
            .value = local_vars[i],
        };
    }
    PettaPlaceSlotSubst subst = {.items = binds, .len = (size_t)nloc};
    Atom *opened = petta_place_subst_slots_rec(arena, tv.body, &subst, 0u);
    if (binds != inline_binds)
        free(binds);
    if (!opened)
        return NULL;
    Atom *lvars = atom_expr(arena, local_vars, nloc);
    return lvars
        ? atom_expr3(arena, atom_symbol_id(arena, g_builtin_syms.sealed_text),
                     lvars, opened)
        : NULL;
}

#endif
