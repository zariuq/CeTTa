#include "term_unify.h"
#include "term_canon.h"
#include "u64_index.h"
#include <stdlib.h>
#include <string.h>

/* A graph reference identifies a node together with its actual parameter
 * values. Different occurrences of a carrier can share this identity. */
static const void *identity(CettaTermGraphAssumptions *seen, Atom *a) {
    return atom_is_rational_value(a) ? term_graph_assumption_key(seen, a, 0) : a;
}

static bool reserve(void **items, size_t *cap, size_t needed, size_t width) {
    if (*cap >= needed)
        return true;
    if (needed > SIZE_MAX / width)
        return false;
    size_t n = *cap ? *cap : 16;
    while (n < needed) {
        if (n > (SIZE_MAX / width) / 2) {
            n = needed;
            break;
        }
        n *= 2;
    }
    void *more = cetta_realloc(*items, n * width);
    if (!more)
        return false;
    *items = more;
    *cap = n;
    return true;
}

typedef struct {
    Atom *value;
    uint32_t parent, field;
} Edge;

bool cetta_unify_edge(Bindings *bindings, const CettaCycleEquation *equations, VarId slot,
                      Atom **out) {
    BindingValue image = bindings_lookup_value_id(bindings, slot);
    if (binding_value_is_contextual(image))
        return false;
    *out = image.skeleton;
    if (*out && atom_is_rational_value(*out))
        for (const CettaCycleEquation *e = equations; e; e = e->previous)
            if (e->sealed == *out || var_id_eq(e->variable, slot)) {
                *out = e->image;
                break;
            }
    return true;
}

/* Close X = F(X,...) at a single back edge, after applying the existing
 * acyclic substitution. The arena only receives a sealed graph. Each
 * remaining free variable is a parameter, shared by its full identity. */
static Atom *seal_graph(Arena *arena, Atom *value, VarId binder, CettaTermConstructors names,
                        Bindings *bindings, const CettaCycleEquation *equations) {
    CettaTermGraph *graph = term_graph_new();
    if (!graph)
        return NULL;
    CettaU64Index nodes = {0};
    CettaTermGraphAssumptions seen = {0};
    CettaVarMap variables = {0};
    Atom **parameters = NULL;
    Edge *todo = NULL;
    size_t count = 0, cap = 0;
    uint32_t root = CETTA_TERM_GRAPH_NO_NODE;
    Atom *out = NULL;
    if (!reserve((void **)&todo, &cap, 1, sizeof(*todo)))
        goto done;
    todo[count++] = (Edge){value, CETTA_TERM_GRAPH_NO_NODE, 0};
    while (count) {
        Edge edge = todo[--count];
        Atom *a = edge.value;
        while (bindings && a->kind == ATOM_VAR) {
            Atom *image;
            if (!cetta_unify_edge(bindings, equations, a->var_id, &image))
                goto done;
            if (!image)
                break;
            a = image;
        }
        const void *key = identity(&seen, a);
        if (!key)
            goto done;
        uint32_t node;
        if (!cetta_u64_index_find(&nodes, (uintptr_t)key, &node)) {
            a = term_graph_open_compound(arena, a, names);
            if (!a)
                goto done;
            if (a->kind == ATOM_VAR) {
                if (!bindings && var_id_eq(a->var_id, binder))
                    node = root;
                else {
                    Atom *prior = cetta_var_map_lookup(&variables, a->var_id);
                    if (prior) {
                        if (!cetta_u64_index_find(&nodes, (uintptr_t)prior, &node))
                            goto done;
                    } else {
                        node = term_graph_add_param(graph, variables.len);
                        if (!cetta_var_map_add(&variables, a->var_id, a))
                            goto done;
                    }
                }
            } else if (cetta_term_is_nil(a, names)) {
                node = term_graph_add_nil(graph);
            } else if (a->kind == ATOM_EXPR) {
                if (!a->expr.len || a->expr.len - 1 > UINT32_MAX ||
                    a->expr.elems[0]->kind != ATOM_SYMBOL)
                    goto done;
                SymbolId name = a->expr.elems[0]->sym_id;
                uint32_t arity = (uint32_t)(a->expr.len - 1);
                node = name == names.cell && arity == 2
                           ? term_graph_add_cell(graph)
                           : term_graph_add_compound(graph, name, arity);
                if (arity > SIZE_MAX - count ||
                    !reserve((void **)&todo, &cap, count + arity, sizeof(*todo)))
                    goto done;
                for (uint32_t i = arity; i; i--)
                    todo[count++] = (Edge){a->expr.elems[i], node, i - 1};
            } else
                node = term_graph_add_leaf(graph, a);
            if (node == CETTA_TERM_GRAPH_NO_NODE ||
                cetta_u64_index_insert(&nodes, (uintptr_t)key, node) !=
                    CETTA_GSLT_U32_INDEX_INSERTED_V1)
                goto done;
        }
        if (edge.parent == CETTA_TERM_GRAPH_NO_NODE)
            root = node;
        else if (!term_graph_set_child(graph, edge.parent, edge.field, node))
            goto done;
    }
    if (!term_graph_seal(graph))
        goto done;
    if (variables.len) {
        parameters = cetta_malloc(variables.len * sizeof(*parameters));
        if (!parameters)
            goto done;
        for (uint32_t i = 0; i < variables.len; i++)
            parameters[i] = variables.items[i].mapped_var;
    }
    out = term_graph_node_value(arena, graph, root, parameters);
done:
    free(parameters);
    free(todo);
    cetta_var_map_free(&variables);
    cetta_u64_index_free(&nodes);
    term_graph_assumptions_free(&seen);
    term_graph_release(graph);
    return out;
}

Atom *cetta_unify_graph(SearchContext *search, Atom *root, const CettaCycleEquation *equations,
                        CettaTermConstructors names) {
    if (!search || !root || !search_context_scratch(search))
        return NULL;
    return seal_graph(search_context_scratch(search), root, VAR_ID_NONE, names,
                      &search_context_builder(search)->current, equations);
}

static bool same_variable(const Atom *a, void *context) {
    return a->kind == ATOM_VAR && var_id_eq(a->var_id, *(const VarId *)context);
}
static CettaUnifyStatus extend(BindingsBuilder *b, Arena *arena, Atom *var, Atom *image,
                               const CettaUnifyPolicy *policy, CettaCycleEquation **pending,
                               Atom *source) {
    /* The binding store already checks reachability. Only a refusal
     * needs a witness distinguishing a back edge from a storage fault. */
    if (bindings_builder_add_var_fresh(b, var, image))
        return CETTA_UNIFY_OK;
    if (image->kind == ATOM_VAR || !atom_has_vars(image))
        return CETTA_UNIFY_CAPACITY;
    Atom *resolved = bindings_apply_graph(&b->current, arena, image);
    if (!resolved)
        return CETTA_UNIFY_CAPACITY;
    bool complete = false;
    if (!atom_graph_any_checked(resolved, same_variable, NULL, &var->var_id, SIZE_MAX, &complete) ||
        !complete)
        return CETTA_UNIFY_CAPACITY;
    if (policy->cycles == CETTA_CYCLE_FAIL)
        return CETTA_UNIFY_MISMATCH;
    if (policy->cycles == CETTA_CYCLE_REPORT)
        return CETTA_UNIFY_OCCURS;
    Atom *sealed = seal_graph(arena, resolved, var->var_id, policy->constructors, NULL, NULL);
    if (!sealed || !bindings_builder_add_var_fresh(b, var, sealed))
        return CETTA_UNIFY_CAPACITY;
    if (policy->equations) {
        if (!arena_try_reserve(arena, sizeof(CettaCycleEquation)))
            return CETTA_UNIFY_CAPACITY;
        CettaCycleEquation *entry = arena_alloc(arena, sizeof(*entry));
        *entry = (CettaCycleEquation){var->var_id, source, sealed, *pending};
        *pending = entry;
    }
    return CETTA_UNIFY_OK;
}
static Atom *resolve(Bindings *env, Atom *a) {
    if (!a || a->kind != ATOM_VAR)
        return a;
    BindingValue resolved;
    if (!bindings_resolve_value_preview(env, binding_value_from_atom(a), &resolved) ||
        binding_value_is_contextual(resolved))
        return NULL;
    return resolved.skeleton;
}

/* A constructor can take part in a later equation. Descend through
 * the original edge when we have it. Opening a sealed copy would
 * give a repeated argument a new root. Bindings still store the
 * acyclic images, and the pair table bounds cyclic traversal. */
static Atom *source_constructor(Bindings *env, const CettaCycleEquation *equations, Atom *source,
                                Atom *value) {
    if (source->kind != ATOM_VAR || !atom_is_rational_value(value))
        return value;
    while (source->kind == ATOM_VAR) {
        Atom *next;
        if (!cetta_unify_edge(env, equations, source->var_id, &next) || !next)
            return value;
        source = next;
    }
    return source;
}

CettaUnifyStatus cetta_unify_compounds(SearchContext *search, Atom *left, Atom *right,
                                       const CettaUnifyPolicy *policy) {
    if (!search || !search_context_scratch(search) || !left || !right || !policy ||
        !policy->leaf_equal || (unsigned)policy->cycles > CETTA_CYCLE_CLOSE)
        return CETTA_UNIFY_INVALID;
    /* Rigid leaves have no edges to follow and no writes to undo. */
    if (left->kind != ATOM_VAR && right->kind != ATOM_VAR && left->kind != ATOM_EXPR &&
        right->kind != ATOM_EXPR && !atom_is_rational_value(left) && !atom_is_rational_value(right))
        return left == right || policy->leaf_equal(left, right) ? CETTA_UNIFY_OK
                                                                : CETTA_UNIFY_MISMATCH;
    BindingsBuilder *b = search_context_builder(search);
    Arena *a = search_context_scratch(search);
    ChoicePoint before = search_context_save(search);
    CettaCycleEquation *pending = policy->equations ? *policy->equations : NULL;
    CettaTermGraphAssumptions visited = {0};
    CettaTermMatchPair small[16], *work = small;
    size_t count = 0, cap = sizeof(small) / sizeof(*small);
    unsigned budget = policy->prefix;
    CettaUnifyStatus result = CETTA_UNIFY_OK;
    for (;;) {
        Atom *original_left = left, *original_right = right;
        left = resolve(&b->current, left);
        right = resolve(&b->current, right);
        if (!left || !right) {
            result = CETTA_UNIFY_INVALID;
            break;
        }
        if (left != right) {
            if (left->kind == ATOM_VAR || right->kind == ATOM_VAR) {
                /* A fresh clause slot meeting a live variable points to it. */
                result = right->kind == ATOM_VAR
                             ? extend(b, a, right, left, policy, &pending, original_left)
                             : extend(b, a, left, right, policy, &pending, original_right);
                if (result != CETTA_UNIFY_OK)
                    break;
            } else {
                if (pending) {
                    left = source_constructor(&b->current, pending, original_left, left);
                    right = source_constructor(&b->current, pending, original_right, right);
                    if (left == right)
                        goto next;
                }
                /* Both sealed and ordinary constructors count towards
                 * the same prefix. A shared subtree can span both. */
                if (!budget && (left->kind == ATOM_EXPR || atom_is_rational_value(left)) &&
                    (right->kind == ATOM_EXPR || atom_is_rational_value(right))) {
                    const void *x = identity(&visited, left);
                    const void *y = identity(&visited, right);
                    bool fresh;
                    if (!x || !y || !term_graph_assume(&visited, x, y, &fresh)) {
                        result = CETTA_UNIFY_CAPACITY;
                        break;
                    }
                    if (!fresh)
                        goto next;
                }
                if (atom_is_rational_value(left) || atom_is_rational_value(right)) {
                    left = term_graph_open_compound(a, left, policy->constructors);
                    right = term_graph_open_compound(a, right, policy->constructors);
                    if (!left || !right) {
                        result = CETTA_UNIFY_INVALID;
                        break;
                    }
                    if (left->kind == ATOM_VAR || right->kind == ATOM_VAR)
                        continue;
                }
                if (left->kind != ATOM_EXPR || right->kind != ATOM_EXPR) {
                    if (left->kind == ATOM_EXPR || right->kind == ATOM_EXPR ||
                        !policy->leaf_equal(left, right)) {
                        result = CETTA_UNIFY_MISMATCH;
                        break;
                    }
                } else {
                    if (!left->expr.len || !right->expr.len ||
                        left->expr.elems[0]->kind != ATOM_SYMBOL ||
                        right->expr.elems[0]->kind != ATOM_SYMBOL) {
                        result = CETTA_UNIFY_INVALID;
                        break;
                    }
                    if (left->expr.len != right->expr.len ||
                        left->expr.elems[0]->sym_id != right->expr.elems[0]->sym_id) {
                        result = CETTA_UNIFY_MISMATCH;
                        break;
                    }
                    if (budget)
                        --budget;
                    CettaExprLen n = left->expr.len - 1;
                    if (n > cap - count) {
                        bool first = work == small;
                        if (first) {
                            work = NULL;
                            cap = 0;
                        }
                        if (n > SIZE_MAX - count ||
                            !reserve((void **)&work, &cap, count + n, sizeof(*work))) {
                            result = CETTA_UNIFY_CAPACITY;
                            break;
                        }
                        if (first)
                            memcpy(work, small, count * sizeof(*work));
                    }
                    for (CettaExprIndex i = n; i; i--)
                        work[count++] =
                            (CettaTermMatchPair){left->expr.elems[i], right->expr.elems[i]};
                }
            }
        }
    next:
        if (!count)
            break;
        CettaTermMatchPair pair = work[--count];
        left = pair.left;
        right = pair.right;
    }
    if (work != small)
        free(work);
    term_graph_assumptions_free(&visited);
    if (result != CETTA_UNIFY_OK)
        search_context_rollback(search, before);
    else if (policy->equations)
        *policy->equations = pending;
    return result;
}
