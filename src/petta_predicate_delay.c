#include "petta_libpl.h"
#include "ordered_partition.h"
#include "petta_clpfd.h"
#include "search_machine.h"
#include <stdlib.h>
#include <string.h>

/* ── Delayed goals across the boundary (delay_service.h) ────────────────── */

typedef struct {
    Atom **items;
    size_t len;
    size_t cap;
} PettaLibplItems;

static bool petta_libpl_add(PettaLibplItems *list, Atom *item) {
    if (list->len == list->cap) {
        size_t next = list->cap ? list->cap * 2u : 8u;
        Atom **grown = cetta_realloc(list->items, sizeof(*grown) * next);
        if (!grown)
            return false;
        list->items = grown;
        list->cap = next;
    }
    list->items[list->len++] = item;
    return true;
}

static int petta_libpl_var_compare(const void *left, const void *right) {
    VarId a = (*(Atom *const *)left)->var_id;
    VarId b = (*(Atom *const *)right)->var_id;
    return var_id_cmp(a, b);
}

/* Each variable of `list` once, ordered by id. */
static void petta_libpl_var_list_unique(PettaLibplItems *list) {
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
static bool petta_libpl_collect_vars(Atom *atom, PettaLibplItems *list) {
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
            ok = petta_libpl_add(list, at);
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
    PettaLibplItems vars = {0};
    PettaLibplItems carried = {0};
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
        Atom *goal = reached[index]->client < CETTA_DELAY_CLIENT_SET ? reached[index]->goal
            : petta_clpfd_statement(arena, delay->service, reached[index]);
        ok = goal && petta_libpl_collect_vars(goal, &carried);
        goals[index] = ok ? bindings_apply_if_vars(environment, arena, goal) : NULL;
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
    PettaLibplItems *vars = cetta_malloc(sizeof(*vars) * (goal_len ? goal_len : 1u));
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
        PettaLibplItems component_vars = {0};
        size_t member_len = 0u;
        for (uint32_t index = (uint32_t)root; ok && index != UINT32_MAX; index = next[index]) {
            members[member_len++] = goals->expr.elems[index];
            for (size_t x = 0u; ok && x < vars[index].len; x++)
                ok = petta_libpl_add(&component_vars,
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

/* The producer issues a balanced conjunction for each connected
 * component. Keep the components intact for wake and rollback, but
 * inspect their individual checks for a pure hypothetical observation.
 * Do not interpret arguments of an opaque goal as further checks. */
static Atom *body_of(Atom *goal) {
    Atom *body;
    return petta_libpl_predicate_body(goal, &body) ? body : goal;
}

struct PettaChecks {
    Arena terms;
    Atom *goals;
    /* The constraints about integers among them, and all that follows. */
    CettaDelayService *known;
    CettaSettled said;
    Atom *culprit;
};

static Atom *fresh_variable(void *arena) {
    return atom_var_with_id(arena, "_", fresh_var_id());
}

/* A domain that comes back from a call of Prolog is written
 * '$restore_attribute'(X, clpfd, D).  It says X in D. */
static Atom *as_constraint(Arena *arena, Atom *goal) {
    Atom *body = body_of(goal);
    if (body->kind != ATOM_EXPR || body->expr.len != 4u ||
        !atom_is_symbol(body->expr.elems[0], "$restore_attribute") ||
        !atom_is_symbol(body->expr.elems[2], "clpfd"))
        return goal;
    return petta_clpfd_compound(arena, "in", body->expr.elems[1], body->expr.elems[3]);
}

PettaChecks *petta_libpl_checks_open(Atom *components) {
    PettaLibplItems todo = {0}, leaves = {0};
    PettaChecks *checks = calloc(1u, sizeof(*checks));
    if (!checks)
        return NULL;
    arena_init(&checks->terms);
    checks->known = cetta_delay_service_new();
    bool ok = checks->known != NULL;
    for (CettaExprIndex i = components->expr.len; ok && i; --i)
        ok = petta_libpl_add(&todo, components->expr.elems[i - 1u]->expr.elems[0]);
    while (ok && todo.len) {
        Atom *item = todo.items[--todo.len];
        Atom *body = body_of(item);
        if (body->kind == ATOM_EXPR && body->expr.len == 3 &&
            atom_is_symbol(body->expr.elems[0], ","))
            ok = petta_libpl_add(&todo, body->expr.elems[2]) &&
                 petta_libpl_add(&todo, body->expr.elems[1]);
        else
            ok = (item = as_constraint(&checks->terms, item)) && petta_libpl_add(&leaves, item);
    }
    Atom *goals = ok && leaves.len <= UINT32_MAX
        ? atom_expr(&checks->terms, leaves.items, (CettaExprLen)leaves.len) : NULL;
    checks->goals = goals ? atom_deep_copy(&checks->terms, goals) : NULL;
    free(todo.items);
    free(leaves.items);
    ok = checks->goals != NULL;
    const PettaClpfdTurn turn = {.service = checks->known, .arena = &checks->terms,
                                 .fresh = fresh_variable, .context = &checks->terms};
    for (CettaExprIndex i = 0u; ok && i < checks->goals->expr.len && !checks->said; ++i)
        if (petta_clpfd_is_constraint(checks->goals->expr.elems[i]))
            checks->said = petta_clpfd_take(&turn, checks->goals->expr.elems[i], &checks->culprit);
    if (!ok || checks->said == CETTA_NO_MEMORY) {
        petta_libpl_checks_close(checks);
        return NULL;
    }
    cetta_delay_commit(checks->known);
    return checks;
}

void petta_libpl_checks_close(PettaChecks *checks) {
    if (!checks)
        return;
    cetta_delay_service_free(checks->known);
    arena_free(&checks->terms);
    free(checks);
}

static int pure_test(Atom *goal) {
    Atom *body = body_of(goal);
    if (body->kind == ATOM_EXPR && body->expr.len == 3 &&
        atom_is_symbol(body->expr.elems[0], "dif")) {
        Atom *x = body->expr.elems[1], *y = body->expr.elems[2];
        if (atom_eq(x, y))
            return 0;
        if (!atom_has_vars(x) && !atom_has_vars(y))
            return 1;
    }
    return 2;
}

/* A check over a local witness of collect, absent or unique may
 * already have been discharged on each such witness. Its variables
 * leave scope on return. A check changed by the surviving solution
 * still matters even for a closed publication such as 'ok'. */
static bool petta_observes_check(const Bindings *bindings, Arena *arena, Atom *scope,
                                 bool publication, Atom *original, Atom *current) {
    if (!scope)
        return false;
    if ((publication && !atom_eq(original, current)) ||
        cetta_observation_atoms_share_variable(original, scope))
        return true;
    Atom *now = bindings_apply_if_vars((Bindings *)bindings, arena, scope);
    return !now || cetta_observation_atoms_share_variable(current, now);
}

typedef struct {
    const Bindings *bindings;
    PettaLibplItems cells;
    Arena *arena;
} PettaBoundCells;

/* What a cell with one value has is known on both sides. */
static bool note_bound_cell(void *context, const CettaDelayGoal *goal) {
    PettaBoundCells *bound = context;
    if (goal->client != CETTA_DELAY_CLIENT_SET || cetta_set_is_single(goal->set) ||
        !bindings_lookup_value_id((Bindings *)bound->bindings, goal->vars[0]).skeleton)
        return true;
    Atom *var = atom_var_with_id(bound->arena, "_", goal->vars[0]);
    return var && petta_libpl_add(&bound->cells, var);
}

/* The constraints meet the values that BUILDER has for their variables, and
 * what follows from that is bound in it: 1, or 0 if it cannot be. */
static int petta_checks_meet(PettaChecks *checks, Arena *arena, BindingsBuilder *builder) {
    enum { AFTER = 1 };
    CettaDelayFound found;
    PettaBoundCells bound = {.arena = arena};
    int result = 1;
    do {
        while (result > 0 && cetta_delay_take_found(checks->known, AFTER, &found)) {
            CettaIntegers n = {arena, false};
            Atom *var = atom_var_with_id(arena, "_", found.var);
            Atom *value = found.same ? atom_var_with_id(arena, "_", found.other) : cetta_end_atom(&n, found.value);
            if (!var || !value)
                result = -1;
            else if (!petta_semantics_match_lowered_head(arena, var, value, builder))
                result = 0;
            else if (!found.same && cetta_delay_meet(checks->known, AFTER, found.var, value))
                result = -1;
        }
        bound.cells.len = 0u;
        bound.bindings = bindings_builder_bindings(builder);
        if (result > 0 && !cetta_delay_visit_live(checks->known, note_bound_cell, &bound))
            result = -1;
        for (size_t i = 0u; result > 0 && i < bound.cells.len; ++i) {
            Atom *var = bound.cells.items[i];
            Atom *value = bindings_apply_if_vars((Bindings *)bound.bindings, arena, var);
            CettaSettled said = value ? cetta_delay_meet(checks->known, AFTER, var->var_id, value) : CETTA_NO_MEMORY;
            if (said)
                result = said == CETTA_NO_MEMORY ? -1 : 0;
        }
    } while (result > 0 && bound.cells.len);
    free(bound.cells.items);
    return result;
}

/* Refine only with pure checks. Tentative matches can run more than
 * once, so a delayed effect does not have permission to run here. */
int petta_libpl_checks_refine(PettaChecks *checks, Arena *arena, BindingsBuilder *builder,
                              Atom *scope, bool publication) {
    if (checks->said)
        return 0;
    int result = petta_checks_meet(checks, arena, builder);
    bool required = false;
    for (CettaExprIndex i = 0; result > 0 && i < checks->goals->expr.len; ++i) {
        const Bindings *bindings = bindings_builder_bindings(builder);
        Atom *original = checks->goals->expr.elems[i];
        Atom *goal = bindings_apply_if_vars((Bindings *)bindings, arena, original);
        int test = !goal ? -1 : !petta_clpfd_is_constraint(original) ? pure_test(goal) : atom_has_vars(goal) ? 2 : 1;
        if (test <= 0)
            result = test;
        else if (test == 2 && petta_observes_check(bindings, arena, scope, publication, original, goal))
            required = true;
    }
    cetta_delay_rollback(checks->known, 0);
    return result > 0 && required ? 2 : result;
}
