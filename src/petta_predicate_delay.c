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

Atom *petta_libpl_delay_checks(Arena *arena, Atom *components) {
    PettaLibplItems todo = {0}, leaves = {0};
    bool ok = true;
    for (CettaExprIndex i = components->expr.len; ok && i; --i) {
        Atom *component = components->expr.elems[i-1];
        ok = petta_libpl_add(&todo, component->expr.elems[0]);
    }
    while (ok && todo.len) {
        Atom *item = todo.items[--todo.len];
        Atom *body = body_of(item);
        if (body->kind == ATOM_EXPR && body->expr.len == 3 &&
            atom_is_symbol(body->expr.elems[0], ",")) {
            ok = petta_libpl_add(&todo, body->expr.elems[2]) &&
                 petta_libpl_add(&todo, body->expr.elems[1]);
            continue;
        }
        if (body->kind == ATOM_EXPR && body->expr.len == 3 &&
            atom_is_symbol(body->expr.elems[0], ":") &&
            atom_is_symbol(body->expr.elems[1], "clpfd") &&
            petta_clpfd_is_relation_goal(body->expr.elems[2]))
            item = body->expr.elems[2];
        ok = petta_libpl_add(&leaves, item);
    }
    Atom *goals = ok && leaves.len <= UINT32_MAX ?
        atom_expr(arena, leaves.items, (CettaExprLen)leaves.len) : NULL;
    free(todo.items);
    free(leaves.items);
    return goals ? atom_deep_copy(arena, goals) : NULL;
}

static bool integer_value(const Atom *x) {
    return x->kind == ATOM_GROUNDED &&
           (x->ground.gkind == GV_INT || x->ground.gkind == GV_BIGINT);
}

/* Indicate which side of an inclusive interval contains the value.
 * A comparison that cannot be justified leaves the test open. */
static int interval_side(Atom *value, Atom *a, Atom *b) {
    int left = -1, right = 1;
    if ((!atom_is_symbol(a, "inf") &&
         (!integer_value(a) || !petta_semantics_term_compare(a, value, &left))) ||
        (!atom_is_symbol(b, "sup") &&
         (!integer_value(b) || !petta_semantics_term_compare(b, value, &right))))
        return 2;
    return left > 0 ? -1 : right < 0 ? 1 : 0;
}

/* A foreign domain arrives as an integer, an inclusive interval or a
 * union. Walk the union without expanding any range, including unbounded
 * ones. Unrecognized syntax cannot authorize a speculative write. */
static int permits_range(Atom *value, Atom *domain) {
    PettaLibplItems pending = {0};
    int result = 0;
    for (;;) {
        Atom *range = body_of(domain);
        int side;
        if (integer_value(range)) {
            side = interval_side(value, range, range);
        } else if (range->kind == ATOM_EXPR && range->expr.len == 3 &&
                   atom_is_symbol(range->expr.elems[0], "..")) {
            side = interval_side(value, range->expr.elems[1], range->expr.elems[2]);
        } else if (range->kind == ATOM_EXPR && range->expr.len == 3 &&
                   atom_is_symbol(range->expr.elems[0], "\\/")) {
            if (!petta_libpl_add(&pending, range->expr.elems[2])) {
                result = -1;
                break;
            }
            domain = range->expr.elems[1];
            continue;
        } else {
            result = 2;
            break;
        }
        if (side == 2) {
            result = 2;
            break;
        }
        if (!side)
            result = 1;
        if (!pending.len)
            break;
        domain = pending.items[--pending.len];
    }
    free(pending.items);
    return result;
}

/* The native provider retains an ordered list of disjoint intervals.
 * Both representations admit the same pure membership test. */
static int permits_integer(Atom *value, Atom *domain) {
    if (value->kind == ATOM_VAR)
        return 2;
    if (!integer_value(value))
        return 0;
    Atom *const *items;
    CettaExprLen count;
    if (!atom_sequence_view(domain, &items, &count))
        return permits_range(value, domain);
    CettaExprIndex lo = 0, hi = count;
    while (lo < hi) {
        CettaExprIndex mid = lo + (hi - lo) / 2;
        Atom *range = body_of(items[mid]);
        if (range->kind != ATOM_EXPR || range->expr.len != 3 ||
            !atom_is_symbol(range->expr.elems[0], "-"))
            return 2;
        int side = interval_side(value, range->expr.elems[1], range->expr.elems[2]);
        if (side == 2)
            return 2;
        if (side < 0)
            hi = mid;
        else if (side > 0)
            lo = mid + 1;
        else
            return 1;
    }
    return 0;
}

/* A predicate provider can return an integer domain as a qualified
 * in/2 goal with interval and union constructors. Interpret only that
 * closed data grammar. Unknown shapes stay with the provider. */
static int residual_domain(Atom *body) {
    if (!body || body->kind != ATOM_EXPR || body->expr.len != 3 ||
        !atom_is_symbol(body->expr.elems[0], ":") ||
        !atom_is_symbol(body->expr.elems[1], "clpfd"))
        return 2;
    Atom *test = body_of(body->expr.elems[2]);
    if (test->kind != ATOM_EXPR || test->expr.len != 3 ||
        !atom_is_symbol(test->expr.elems[0], "in"))
        return 2;
    Atom *value = test->expr.elems[1];
    if (value->kind == ATOM_VAR) return 2;
    bool integer = integer_value(value);
    int result = 0;
    PettaLibplItems pending = {0};
    Atom *item = test->expr.elems[2];
    for (;;) {
        Atom *d = body_of(item);
        if (integer_value(d)) {
            int order = 0;
            if (integer && !petta_semantics_term_compare(value, d, &order)) {
                result = 2;
                break;
            }
            result |= integer && order == 0;
        } else if (d->kind == ATOM_EXPR && d->expr.len == 3 &&
                   atom_is_symbol(d->expr.elems[0], "..")) {
            Atom *lo = d->expr.elems[1], *hi = d->expr.elems[2];
            int left = -1, right = -1;
            if ((!atom_is_symbol(lo, "inf") &&
                 (!integer_value(lo) || (integer && !petta_semantics_term_compare(lo, value, &left)))) ||
                (!atom_is_symbol(hi, "sup") &&
                 (!integer_value(hi) || (integer && !petta_semantics_term_compare(value, hi, &right))))) {
                result = 2;
                break;
            }
            result |= integer && left <= 0 && right <= 0;
        } else if (d->kind == ATOM_EXPR && d->expr.len == 3 &&
                   atom_is_symbol(d->expr.elems[0], "\\/")) {
            if (!petta_libpl_add(&pending, d->expr.elems[2])) { result = -1; break; }
            item = d->expr.elems[1];
            continue;
        } else {
            result = 2;
            break;
        }
        if (!pending.len) break;
        item = pending.items[--pending.len];
    }
    free(pending.items);
    return result;
}

/* Recheck an already-posted domain before re-entering the predicate
 * provider. Calling in/2 with an incompatible fresh argument would raise
 * a formation error. Here it is a failed substitution. A component can
 * also carry other goals. Never step over an opaque call or discard it. */
int petta_libpl_check_wake(Arena *arena, const Bindings *bindings, Atom *goal) {
    Atom *item = body_of(goal);
    if (item->kind != ATOM_EXPR || item->expr.len != 3 ||
        (!atom_is_symbol(item->expr.elems[0], ":") &&
         !atom_is_symbol(item->expr.elems[0], ",")))
        return 2;
    PettaLibplItems pending = {0};
    int result = 1;
    for (;;) {
        item = body_of(item);
        if (item->kind == ATOM_EXPR && item->expr.len == 3 &&
            atom_is_symbol(item->expr.elems[0], ",")) {
            if (!petta_libpl_add(&pending, item->expr.elems[2])) { result = -1; break; }
            item = item->expr.elems[1];
            continue;
        }
        Atom *current = bindings_apply_if_vars((Bindings *)bindings, arena, item);
        int answered = current ? residual_domain(body_of(current)) : -1;
        if (answered == 2 && item->kind == ATOM_EXPR && item->expr.len == 3 &&
            atom_is_symbol(item->expr.elems[0], "dif")) {
            result = 2;  /* pure, but the provider must still check it */
        } else if (answered != 1) {
            result = answered;
            break;
        }
        if (!pending.len) break;
        item = pending.items[--pending.len];
    }
    free(pending.items);
    return result;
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
    if (body->kind == ATOM_EXPR && body->expr.len == 4 &&
        atom_is_symbol(body->expr.elems[0], "$restore_attribute") &&
        atom_is_symbol(body->expr.elems[2], "clpfd"))
        return permits_integer(body->expr.elems[1], body->expr.elems[3]);
    return residual_domain(body);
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

/* Refine only with pure checks. Tentative matches can run more than
 * once, so a delayed effect does not have permission to run here.
 * Integer equations can determine another variable. Each such pass
 * reduces the number of unbound variables in this finite packet. */
int petta_libpl_delay_refine(Arena *arena, BindingsBuilder *builder, Atom *checks,
                             Atom *scope, bool publication, Atom **error) {
    bool changed, pending, required;
    do {
        changed = pending = required = false;
        for (CettaExprIndex i = 0; i < checks->expr.len; ++i) {
            const Bindings *bindings = bindings_builder_bindings(builder);
            Atom *original = checks->expr.elems[i];
            Atom *goal = bindings_apply_if_vars((Bindings *)bindings, arena, original);
            if (!goal)
                return -1;
            if (petta_clpfd_is_relation_goal(goal)) {
                PettaClpfdDecision d;
                if (!petta_clpfd_recheck(arena, goal, &d))
                    return -1;
                switch (d.kind) {
                case PETTA_CLPFD_FAILS: return 0;
                case PETTA_CLPFD_RAISES: *error = d.error; return -1;
                case PETTA_CLPFD_HOLDS: continue;
                case PETTA_CLPFD_BINDS:
                    if (!petta_semantics_match_lowered_head(arena, d.variable, d.value, builder))
                        return -1;
                    changed = true;
                    continue;
                case PETTA_CLPFD_RESIDUAL: break;
                }
            } else {
                int test = pure_test(goal);
                if (test < 0)
                    return -1;
                if (test == 0)
                    return 0;
                if (test == 1)
                    continue;
            }
            pending = true;
            if (petta_observes_check(bindings, arena, scope, publication, original, goal))
                required = true;
        }
    } while (changed && pending);
    return required ? 2 : 1;
}
