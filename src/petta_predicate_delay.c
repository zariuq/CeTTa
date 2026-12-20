#include "petta_libpl.h"
#include "ordered_partition.h"
#include <stdlib.h>
#include <string.h>

/* ── Delayed goals across the boundary (delay_service.h) ────────────────── */

typedef struct {
    Atom **items;
    size_t len;
    size_t cap;
} PettaLibplVarList;

static bool petta_libpl_var_list_add(PettaLibplVarList *list, Atom *var) {
    if (list->len == list->cap) {
        size_t next = list->cap ? list->cap * 2u : 8u;
        Atom **grown = cetta_realloc(list->items, sizeof(*grown) * next);
        if (!grown)
            return false;
        list->items = grown;
        list->cap = next;
    }
    list->items[list->len++] = var;
    return true;
}

static int petta_libpl_var_compare(const void *left, const void *right) {
    VarId a = (*(Atom *const *)left)->var_id;
    VarId b = (*(Atom *const *)right)->var_id;
    return var_id_cmp(a, b);
}

/* Each variable of `list` once, ordered by id. */
static void petta_libpl_var_list_unique(PettaLibplVarList *list) {
    if (list->len < 2u)
        return;
    qsort(list->items, list->len, sizeof(*list->items),
          petta_libpl_var_compare);
    size_t kept = 1u;
    for (size_t index = 1u; index < list->len; index++) {
        if (!var_id_eq(list->items[index]->var_id, list->items[kept - 1u]->var_id))
            list->items[kept++] = list->items[index];
    }
    list->len = kept;
}

typedef struct {
    VarId var;
    uint32_t goal;
} PettaLibplVarPair;

static int petta_libpl_var_pair_compare(const void *left, const void *right) {
    const PettaLibplVarPair *a = left, *b = right;
    if (!var_id_eq(a->var, b->var))
        return var_id_cmp(a->var, b->var);
    return (a->goal > b->goal) - (a->goal < b->goal);
}

/* The occurrences of variables in `atom`, appended to `list`. */
static bool petta_libpl_collect_vars(Atom *atom, PettaLibplVarList *list) {
    Atom *inline_stack[32];
    Atom **stack = inline_stack;
    size_t len = 0u;
    size_t cap = 32u;
    bool ok = true;
    if (atom && atom_has_vars(atom))
        stack[len++] = atom;
    while (ok && len > 0u) {
        Atom *at = stack[--len];
        if (at->kind == ATOM_VAR) {
            ok = petta_libpl_var_list_add(list, at);
            continue;
        }
        if (at->kind != ATOM_EXPR)
            continue;
        for (CettaExprIndex index = at->expr.len; ok && index > 0u; index--) {
            Atom *child = at->expr.elems[index - 1u];
            if (!child || !atom_has_vars(child))
                continue;
            if (len == cap) {
                size_t next = cap * 2u;
                Atom **grown = stack == inline_stack
                    ? cetta_malloc(sizeof(*grown) * next)
                    : cetta_realloc(stack, sizeof(*grown) * next);
                if (!grown) {
                    ok = false;
                    break;
                }
                if (stack == inline_stack)
                    memcpy(grown, inline_stack, sizeof(*grown) * len);
                stack = grown;
                cap = next;
            }
            stack[len++] = child;
        }
    }
    if (stack != inline_stack)
        free(stack);
    return ok;
}

/* The conjunction of goals[0..len) in order, as a balanced tree of ','
 * nodes, so its depth grows with the logarithm of its length; the goal
 * itself for one.  Each ',' is a Prolog compound, as the goals read back
 * are: a nested conjunction is a goal, not the list (',' g c). */
static Atom *petta_libpl_conjunction(Arena *arena, Atom *const *goals,
                                     size_t len) {
    if (len == 0u)
        return NULL;
    if (len == 1u)
        return goals[0];
    size_t half = len / 2u;
    Atom *left = petta_libpl_conjunction(arena, goals, half);
    Atom *right = petta_libpl_conjunction(arena, goals + half, len - half);
    Atom *comma = atom_symbol(arena, ",");
    Atom *node = left && right && comma
        ? atom_expr3(arena, comma, left, right) : NULL;
    return node ? atom_petta_prolog_compound(arena, node) : NULL;
}

/*
 * The goals the caller's service holds on the call's variables, carried
 * into the call as one conjunction posted before its goal, so the
 * constraints and attributes stand as they did when the goals were read
 * back.  Each goal is carried once with every variable it waits on; the
 * variables are recorded for the answers to withdraw.
 */
bool petta_libpl_delay_collect(PettaLibplDelay *delay, Arena *arena,
                                      const Bindings *environment,
                                      Atom *expression) {
    if (!delay || !cetta_delay_watching(delay->service))
        return true;
    /* The goals connected to the call's variables, directly or through one
     * another, in the order they were suspended (cetta_delay_reach). */
    PettaLibplVarList vars = {0};
    PettaLibplVarList carried = {0};
    VarId *ids = NULL;
    const CettaDelayGoal **reached = NULL;
    uint32_t reached_len = 0u;
    bool ok = petta_libpl_collect_vars(expression, &vars) &&
              vars.len <= UINT32_MAX;
    if (ok && vars.len > 0u) {
        ids = cetta_malloc(sizeof(*ids) * vars.len);
        ok = ids != NULL;
        for (size_t index = 0u; ok && index < vars.len; index++)
            ids[index] = vars.items[index]->var_id;
        ok = ok && cetta_delay_reach(delay->service, ids,
                                     (uint32_t)vars.len, &reached,
                                     &reached_len);
    }
    Atom **goals = ok && reached_len
        ? arena_alloc(arena, sizeof(*goals) * reached_len) : NULL;
    for (uint32_t index = 0u; ok && index < reached_len; index++) {
        /* Each goal is carried with every variable it waits on. */
        ok = petta_libpl_collect_vars(reached[index]->goal, &carried);
        goals[index] = ok ? bindings_apply_if_vars(environment, arena,
                                                   reached[index]->goal)
                          : NULL;
        ok = ok && goals[index] != NULL;
    }
    if (ok && reached_len > 0u) {
        delay->carried = petta_libpl_conjunction(arena, goals, reached_len);
        ok = delay->carried != NULL;
    }
    petta_libpl_var_list_unique(&carried);
    if (ok && carried.len > 0u) {
        delay->carried_vars = arena_alloc(
            arena, sizeof(*delay->carried_vars) * carried.len);
        memcpy(delay->carried_vars, carried.items,
               sizeof(*delay->carried_vars) * carried.len);
        delay->carried_len = carried.len;
    }
    free(reached);
    free(ids);
    free(carried.items);
    free(vars.items);
    return ok;
}

/* Partition the residual goals into connected components. Independent
 * components can wake independently. A component retains source order. */
bool petta_libpl_delay_packet(const PettaLibplDelay *delay, Arena *arena,
                              Atom *goals, Atom **payload) {
    *payload = NULL;
    if (goals && (goals->kind != ATOM_EXPR || goals->expr.len > UINT32_MAX))
        return false;
    size_t carried = delay ? delay->carried_len : 0u;
    CettaExprLen goal_len = goals ? goals->expr.len : 0u;
    if (goal_len == 0u && carried == 0u)
        return true;
    /* Components: goals sharing a variable, by union-find over goals, the
     * shared variables found as runs of one id among (variable, goal) pairs
     * ordered by id. */
    uint32_t *parent = cetta_malloc(sizeof(*parent) * (goal_len ? goal_len : 1u));
    PettaLibplVarList *vars = cetta_malloc(sizeof(*vars) * (goal_len ? goal_len : 1u));
    PettaLibplVarPair *pairs = NULL;
    size_t pair_len = 0u;
    bool ok = parent && vars;
    if (vars)
        memset(vars, 0, sizeof(*vars) * goal_len);
    for (CettaExprLen index = 0u; ok && index < goal_len; index++) {
        parent[index] = (uint32_t)index;
        ok = petta_libpl_collect_vars(goals->expr.elems[index], &vars[index]);
        if (ok && vars[index].len <= SIZE_MAX / sizeof(*pairs) - pair_len)
            pair_len += vars[index].len;
        else
            ok = false;
    }
    if (ok && pair_len > 0u) {
        pairs = cetta_malloc(sizeof(*pairs) * pair_len);
        ok = pairs != NULL;
        pair_len = 0u;
        for (CettaExprLen index = 0u; ok && index < goal_len; index++) {
            for (size_t x = 0u; x < vars[index].len; x++)
                pairs[pair_len++] = (PettaLibplVarPair){
                    vars[index].items[x]->var_id, (uint32_t)index};
        }
        if (ok)
            qsort(pairs, pair_len, sizeof(*pairs),
                  petta_libpl_var_pair_compare);
    }
    CettaOrderedPartition classes = {.records = parent, .stride = sizeof(*parent)};
    for (size_t index = 1u; ok && index < pair_len; index++)
        if (var_id_eq(pairs[index].var, pairs[index - 1u].var))
            cetta_classes_join(classes, pairs[index - 1u].goal, pairs[index].goal);
    free(pairs);
    Atom **components = ok && goal_len
        ? arena_alloc(arena, sizeof(*components) * goal_len) : NULL;
    CettaExprLen component_len = 0u;
    /* Roots are the least indices. Link each component backwards into
     * source order once, avoiding a scan and a full allocation per root. */
    Atom **members = ok && goal_len
        ? arena_alloc(arena, sizeof(*members) * goal_len) : NULL;
    uint32_t *next = ok && goal_len
        ? arena_alloc(arena, sizeof(*next) * goal_len) : NULL;
    if (ok && goal_len && (!members || !components || !next))
        ok = false;
    for (CettaExprLen i = 0; ok && i < goal_len; ++i) {
        parent[i] = parent[parent[i]];
        next[i] = UINT32_MAX;
    }
    for (CettaExprLen i = goal_len; ok && i > 0u; --i) {
        uint32_t j = (uint32_t)(i - 1), root = parent[j];
        if (root != j) {
            next[j] = next[root];
            next[root] = j;
        }
    }
    for (CettaExprLen root = 0u; ok && root < goal_len; root++) {
        if (parent[root] != (uint32_t)root)
            continue;
        PettaLibplVarList component_vars = {0};
        size_t member_len = 0u;
        for (uint32_t index = (uint32_t)root; ok && index != UINT32_MAX; index = next[index]) {
            members[member_len++] = goals->expr.elems[index];
            for (size_t x = 0u; ok && x < vars[index].len; x++)
                ok = petta_libpl_var_list_add(&component_vars,
                                              vars[index].items[x]);
        }
        petta_libpl_var_list_unique(&component_vars);
        Atom **items = ok
            ? arena_alloc(arena, sizeof(*items) * (component_vars.len + 1u))
            : NULL;
        if (items) {
            items[0] = petta_libpl_conjunction(arena, members, member_len);
            for (size_t x = 0u; x < component_vars.len; x++)
                items[x + 1u] = component_vars.items[x];
            components[component_len] = items[0]
                ? atom_expr(arena, items,
                            (CettaExprLen)component_vars.len + 1u)
                : NULL;
            ok = components[component_len++] != NULL;
        } else {
            ok = false;
        }
        free(component_vars.items);
    }
    for (CettaExprLen index = 0u; vars && index < goal_len; index++)
        free(vars[index].items);
    free(vars);
    free(parent);
    if (!ok)
        return false;
    Atom *carried_atom = atom_expr(arena, delay ? delay->carried_vars : NULL,
                                   (CettaExprLen)carried);
    Atom *component_atom = atom_expr(arena, components, component_len);
    *payload = carried_atom && component_atom
        ? atom_expr2(arena, carried_atom, component_atom) : NULL;
    return *payload != NULL;
}
