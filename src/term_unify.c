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

/* A foreign value of its own class. The copies of a mark share one record. */
typedef struct {
    CettaForeignHold hold;
    _Atomic uint32_t holders;
    Atom *value;
} CycleMark;
static void mark_retain(void *mark) {
    atomic_fetch_add_explicit(&((CycleMark *)mark)->holders, 1, memory_order_relaxed);
}
static void mark_release(void *mark) {
    if (atomic_fetch_sub_explicit(&((CycleMark *)mark)->holders, 1, memory_order_acq_rel) == 1)
        free(mark);
}
static void mark_expire(void *mark) {
    ((CycleMark *)mark)->value = NULL;
    mark_release(mark);
}
Atom *cetta_cycle_mark(Arena *arena, Atom *value) {
    CycleMark *mark = cetta_malloc(sizeof(*mark));
    if (!mark)
        return NULL;
    *mark = (CycleMark){.hold = {.retain = mark_retain, .release = mark_release}, .value = value};
    atomic_init(&mark->holders, 1);
    Atom *atom = arena_retain_owner(arena, mark, mark_retain, mark_expire)
                     ? atom_foreign(arena, (CettaForeignValue *)mark) : NULL;
    mark_release(mark);
    return atom;
}
Atom *cetta_cycle_foreign_image(const Atom *a) {
    const CycleMark *mark = a->ground.ptr;
    return mark->hold.retain == mark_retain ? mark->value : NULL;
}
static bool is_mark(const Atom *a, void *unused) {
    (void)unused;
    return cetta_cycle_image(a) != NULL;
}
static bool has_no_identity(const Atom *a, void *unused) {
    (void)unused;
    return !(a->flags & ATOM_FLAG_HAS_IDENTITY_GROUNDED);
}
bool cetta_cycle_marked(const Atom *a) {
    return !has_no_identity(a, NULL) && atom_shared_any(a, is_mark, has_no_identity, NULL);
}
static Atom *behind(Atom *a) {
    Atom *value = a ? cetta_cycle_image(a) : NULL;
    return value ? value : a;
}

bool cetta_unify_edge(Bindings *bindings, VarId slot, Atom **out) {
    BindingValue image = bindings_lookup_value_id(bindings, slot);
    if (binding_value_is_contextual(image))
        return false;
    *out = behind(image.skeleton);
    return true;
}

static bool record_variable(const Atom *a, void *ctx) {
    CettaVarMap *support = ctx;
    return a->kind == ATOM_VAR && !cetta_var_map_lookup(support, a->var_id) &&
           !cetta_var_map_add(support, a->var_id, (Atom *)a);
}
static bool closed_branch(const Atom *a, void *unused) {
    (void)unused;
    return !atom_has_vars(a);
}

static bool extend_support(CettaVarMap *support, Atom *a) {
    if (!a || !atom_has_vars(a))
        return true;
    if (a->kind == ATOM_VAR)
        return !record_variable(a, support);
    bool complete = false;
    return !atom_graph_any_checked(a, record_variable, closed_branch, support, SIZE_MAX, &complete) &&
           complete;
}

bool cetta_unify_support(CettaVarMap *support, Bindings *bindings, Atom *const *roots,
                         size_t count) {
    if (!support || (count && !roots))
        return false;
    /* The append order is also the work queue. Each newly encountered
       identity contributes its edge once, even around a back edge. */
    uint32_t first = support->len;
    for (size_t i = 0; i < count; ++i)
        if (!extend_support(support, roots[i]))
            return false;
    for (uint32_t i = first; bindings && i < support->len; ++i) {
        Atom *image;
        if (!cetta_unify_edge(bindings, support->items[i].source_id, &image) ||
            !extend_support(support, image))
            return false;
    }
    return true;
}

/* The arena only receives a sealed graph. Each free variable is a parameter,
 * shared by its full identity. */
Atom *cetta_unify_graph(SearchContext *search, Atom *value, CettaTermConstructors names) {
    if (!search || !value || !search_context_scratch(search))
        return NULL;
    Arena *arena = search_context_scratch(search);
    Bindings *bindings = &search_context_builder(search)->current;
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
        Atom *a = behind(edge.value);
        while (a->kind == ATOM_VAR) {
            Atom *image;
            if (!cetta_unify_edge(bindings, a->var_id, &image))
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
            CettaTermGraphKind kind;
            a = term_graph_open_labelled(arena, a, names, &kind);
            if (!a)
                goto done;
            if (a->kind == ATOM_VAR) {
                Atom *prior = cetta_var_map_lookup(&variables, a->var_id);
                if (prior) {
                    if (!cetta_u64_index_find(&nodes, (uintptr_t)prior, &node))
                        goto done;
                } else {
                    node = term_graph_add_param(graph, variables.len);
                    if (!cetta_var_map_add(&variables, a->var_id, a))
                        goto done;
                }
            } else if (kind == CETTA_TERM_GRAPH_NIL) {
                node = term_graph_add_nil(graph);
            } else if (a->kind == ATOM_EXPR) {
                if (!a->expr.len || a->expr.len - 1 > UINT32_MAX ||
                    a->expr.elems[0]->kind != ATOM_SYMBOL)
                    goto done;
                SymbolId name = atom_symbol_current_id(a->expr.elems[0]);
                uint32_t arity = (uint32_t)(a->expr.len - 1);
                node = kind == CETTA_TERM_GRAPH_CELL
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

/* A refused store write leaves the store as it was: the bind undoes its
 * own writes, back to a mark above everything made before it. So when one
 * variable meets one value, that write is the call's only effect and needs
 * no checkpoint. The checkpoint is taken before anything a later
 * failure must undo: a descent into a compound pair, which can write
 * several times, and the cycle path, which allocates and writes again.
 * (A coalescing write region shares one checkpoint among its writes; only
 * PeTTa's structural matcher opens one, never around this call.) */
typedef struct {
    SearchContext *search;
    ChoicePoint mark;
    bool taken;
} Undo;
static void checkpoint(Undo *undo) {
    if (!undo->taken) {
        undo->mark = search_context_save(undo->search);
        undo->taken = true;
    }
}

/* What a policy other than closing makes of VAR in the image it is to have. */
static CettaUnifyStatus occurs(BindingsBuilder *b, Atom *var, Atom *image,
                               const CettaUnifyPolicy *policy) {
    CettaVarMap support = {0};
    bool complete = cetta_unify_support(&support, &b->current, &image, 1);
    bool found = complete && cetta_var_map_lookup(&support, var->var_id);
    cetta_var_map_free(&support);
    return !complete                           ? CETTA_UNIFY_CAPACITY
           : !found                            ? CETTA_UNIFY_OK
           : policy->cycles == CETTA_CYCLE_FAIL ? CETTA_UNIFY_MISMATCH
                                                : CETTA_UNIFY_OCCURS;
}
/* The store refuses a value that reaches the variable. It also does when it
 * finds no memory. A mark is right in both cases, but a verdict has to know. */
static CettaUnifyStatus refused(Undo *undo, BindingsBuilder *b, Arena *arena, Atom *var,
                                Atom *image, const CettaUnifyPolicy *policy) {
    if (image->kind == ATOM_VAR || !atom_has_vars(image))
        return CETTA_UNIFY_CAPACITY;
    if (policy->cycles != CETTA_CYCLE_CLOSE) {
        CettaUnifyStatus status = occurs(b, var, image, policy);
        return status == CETTA_UNIFY_OK ? CETTA_UNIFY_CAPACITY : status;
    }
    checkpoint(undo);
    Atom *mark = cetta_cycle_mark(arena, image);
    if (!mark || !bindings_builder_add_var_fresh(b, var, mark))
        return CETTA_UNIFY_CAPACITY;
    *policy->marked = true;
    if (policy->closed)
        *policy->closed = (CettaUnifyCycle){var, image};
    return CETTA_UNIFY_OK;
}
/* The store does not look behind a mark. */
static CettaUnifyStatus admitted(BindingsBuilder *b, Atom *var, Atom *image,
                                 const CettaUnifyPolicy *policy, bool marked) {
    return marked && image->kind != ATOM_VAR && atom_has_vars(image)
               ? occurs(b, var, image, policy) : CETTA_UNIFY_OK;
}
static CettaUnifyStatus extend(Undo *undo, BindingsBuilder *b, Arena *arena, Atom *var,
                               Atom *image, const CettaUnifyPolicy *policy, bool marked) {
    if (bindings_builder_add_var_fresh(b, var, image))
        return admitted(b, var, image, policy, marked);
    return refused(undo, b, arena, var, image, policy);
}
static Atom *resolve_value(Bindings *env, BindingValue value) {
    for (;;) {
        BindingValue resolved;
        if (!bindings_resolve_value_preview(env, value, &resolved) ||
            binding_value_is_contextual(resolved))
            return NULL;
        Atom *next = behind(resolved.skeleton);
        if (next == resolved.skeleton || next->kind != ATOM_VAR)
            return next;
        value = binding_value_from_atom(next);
    }
}
static Atom *resolve(Bindings *env, Atom *a) {
    if (!a || a->kind != ATOM_VAR)
        return a;
    return resolve_value(env, binding_value_from_atom(a));
}

/* Whether the free variable FROM has to refer to the free variable TO, and
 * not the other way round. */
static bool refers(const CettaUnifyPolicy *policy, const Atom *from, const Atom *to) {
    bool inner = cetta_frame_identity_eq(from->var_id.epoch, policy->locations);
    bool outer = cetta_frame_identity_eq(to->var_id.epoch, policy->locations);
    return outer && (!inner || from->var_id.base > to->var_id.base);
}

/* An exposed symbol stays fixed under substitution (ScopedRigidPaths).
 * A single edge opposite a literal can refute the entire row without
 * any speculative writes. A longer alias stays for the ordered walk. */
static bool field_clash(Bindings *env, Atom *left, Atom *right,
                        bool (*equal)(Atom *, Atom *)) {
    for (CettaExprIndex i = 1; i < left->expr.len; ++i) {
        Atom *x = left->expr.elems[i];
        Atom *y = right->expr.elems[i];
        if (!x || !y)
            return false;
        bool first = x->kind == ATOM_VAR;
        Atom *var = first ? x : y;
        Atom *symbol = first ? y : x;
        if (symbol->kind != ATOM_SYMBOL || var->kind != ATOM_VAR)
            continue;
        BindingValue edge = bindings_lookup_value_id(env, var->var_id);
        Atom *v = edge.skeleton;
        if (v && v->kind == ATOM_SYMBOL && v != symbol && !binding_value_is_contextual(edge) &&
            !(first ? equal(v, symbol) : equal(symbol, v)))
            return true;
    }
    return false;
}
CettaUnifyStatus cetta_unify_compounds(SearchContext *search, Atom *left, Atom *right,
                                       const CettaUnifyPolicy *policy) {
    if (!search || !search_context_scratch(search) || !left || !right || !policy ||
        !policy->leaf_equal || (unsigned)policy->cycles > CETTA_CYCLE_CLOSE ||
        (policy->cycles == CETTA_CYCLE_CLOSE && !policy->marked))
        return CETTA_UNIFY_INVALID;
    /* Rigid leaves have no edges to follow and no writes to undo. */
    if (left->kind != ATOM_VAR && right->kind != ATOM_VAR && left->kind != ATOM_EXPR &&
        right->kind != ATOM_EXPR && !atom_is_rational_value(left) && !atom_is_rational_value(right))
        return left == right || policy->leaf_equal(left, right) ? CETTA_UNIFY_OK
                                                                : CETTA_UNIFY_MISMATCH;
    BindingsBuilder *b = search_context_builder(search);
    Arena *a = search_context_scratch(search);
    Undo undo = {.search = search};
    bool marked = policy->cycles != CETTA_CYCLE_CLOSE && policy->marked && *policy->marked;
    CettaTermGraphAssumptions visited = {0};
    CettaTermMatchPair small[16], *work = small;
    size_t count = 0, cap = sizeof(small) / sizeof(*small);
    unsigned budget = policy->prefix;
    bool locates = !cetta_frame_identity_is_none(policy->locations);
    /* A direct equation of two slots in one frame can point back to
     * the lower slot. Compound arguments keep the caller's order. */
    if (left->kind == ATOM_VAR && right->kind == ATOM_VAR &&
        cetta_frame_identity_eq(left->var_id.epoch, right->var_id.epoch) &&
        left->var_id.base > right->var_id.base) {
        Atom *prior = right;
        right = left;
        left = prior;
    }
    if (marked)
        checkpoint(&undo);
    CettaUnifyStatus result = CETTA_UNIFY_OK;
    for (;;) {
        Atom *original_left = left, *original_right = right;
        if (left->kind == ATOM_VAR || right->kind == ATOM_VAR) {
            /* Bind the variable to the resolved other side unless the store
             * reports a binding it already has, so an unbound variable is
             * looked up once, by the write. The side and direction are
             * those of the resolved pair below. */
            bool on_right = right->kind == ATOM_VAR;
            Atom *var = on_right ? right : left;
            Atom *value = resolve(&b->current, on_right ? left : right);
            BindingValue held;
            if (!value) {
                result = CETTA_UNIFY_INVALID;
                break;
            }
            /* The variable of the pair that can be replaced is not the one
             * to be bound. */
            if (locates && value->kind == ATOM_VAR && value != var && refers(policy, value, var)) {
                Atom *image = resolve(&b->current, var);
                if (!image) {
                    result = CETTA_UNIFY_INVALID;
                    break;
                }
                if (image == value || (image->kind == ATOM_VAR &&
                                       var_id_eq(image->var_id, value->var_id)))
                    goto next;
                bool turn = image->kind == ATOM_VAR && !refers(policy, value, image);
                result = extend(&undo, b, a, turn ? image : value, turn ? value : image, policy,
                                marked);
                if (result != CETTA_UNIFY_OK)
                    break;
                goto next;
            }
            if (bindings_builder_add_var_unless_bound(b, var, value, &held)) {
                result = admitted(b, var, value, policy, marked);
                if (result != CETTA_UNIFY_OK)
                    break;
                goto next;
            }
            if (!held.skeleton) {
                result = refused(&undo, b, a, var, value, policy);
                if (result != CETTA_UNIFY_OK)
                    break;
                goto next;
            }
            Atom *image = resolve_value(&b->current, held);
            if (!image) {
                result = CETTA_UNIFY_INVALID;
                break;
            }
            left = on_right ? value : image;
            right = on_right ? image : value;
        }
        if (left != right) {
            if (left->kind == ATOM_VAR || right->kind == ATOM_VAR) {
                /* If just one side followed an alias to an unbound
                 * representative, keep that representative. Repeatedly
                 * adjoining a fresh name then leaves the old paths short. */
                bool keep_right = left->kind == ATOM_VAR && left == original_left &&
                                  right != original_right;
                if (locates && left->kind == ATOM_VAR && right->kind == ATOM_VAR)
                    keep_right = refers(policy, left, right) ||
                                 (keep_right && !refers(policy, right, left));
                result = right->kind == ATOM_VAR && !keep_right
                             ? extend(&undo, b, a, right, left, policy, marked)
                             : extend(&undo, b, a, left, right, policy, marked);
                if (result != CETTA_UNIFY_OK)
                    break;
            } else {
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
                    checkpoint(&undo);
                    CettaTermGraphKind x, y;
                    left = term_graph_open_labelled(a, left, policy->constructors, &x);
                    right = term_graph_open_labelled(a, right, policy->constructors, &y);
                    if (!left || !right) {
                        result = CETTA_UNIFY_INVALID;
                        break;
                    }
                    if (left->kind == ATOM_VAR || right->kind == ATOM_VAR)
                        continue;
                    if (x != y) {
                        result = CETTA_UNIFY_MISMATCH;
                        break;
                    }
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
                        atom_symbol_current_id(left->expr.elems[0]) != atom_symbol_current_id(right->expr.elems[0])) {
                        result = CETTA_UNIFY_MISMATCH;
                        break;
                    }
                    CettaExprLen n = left->expr.len - 1;
                    /* Pairs already have a short walk. Wider rows have
                     * their own batch test. An occurs error must keep
                     * precedence over a later disagreement. */
                    if (n > 2 && n < CETTA_VAR_INDEX_SCAN && !undo.taken &&
                        policy->cycles == CETTA_CYCLE_CLOSE &&
                        field_clash(&b->current, left, right, policy->leaf_equal)) {
                        result = CETTA_UNIFY_MISMATCH;
                        break;
                    }
                    checkpoint(&undo);
                    if (budget)
                        --budget;
                    if (n >= CETTA_VAR_INDEX_SCAN && !marked && !locates) {
                        BindingsBatchResult batch = bindings_try_triangular(
                            NULL, b, left->expr.elems + 1, right->expr.elems + 1, n);
                        if (batch == BINDINGS_BATCH_FAILED) {
                            result = CETTA_UNIFY_CAPACITY;
                            break;
                        }
                        if (batch == BINDINGS_BATCH_OK)
                            goto next;
                    }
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
    if (visited.slots || visited.carriers || visited.carrier_contexts)
        term_graph_assumptions_free(&visited);
    if (result != CETTA_UNIFY_OK && undo.taken)
        search_context_rollback(search, undo.mark);
    return result;
}

CettaUnifyStatus cetta_unify_replace(SearchContext *search, Atom *location, Atom *value,
                                     const CettaUnifyPolicy *policy) {
    if (!search || !search_context_scratch(search) || !location || !value || !policy ||
        location->kind != ATOM_VAR || (unsigned)policy->cycles > CETTA_CYCLE_CLOSE ||
        (policy->cycles == CETTA_CYCLE_CLOSE && !policy->marked))
        return CETTA_UNIFY_INVALID;
    BindingsBuilder *b = search_context_builder(search);
    Undo undo = {.search = search};
    bool marked = policy->cycles != CETTA_CYCLE_CLOSE && policy->marked && *policy->marked;
    Atom *image = resolve(&b->current, value);
    if (!image)
        return CETTA_UNIFY_INVALID;
    checkpoint(&undo);
    CettaUnifyStatus result = CETTA_UNIFY_CAPACITY;
    if (bindings_builder_unbind(b, location->var_id)) {
        bool turn = image->kind == ATOM_VAR && refers(policy, image, location);
        result = image->kind == ATOM_VAR && var_id_eq(image->var_id, location->var_id)
                     ? CETTA_UNIFY_OK
                     : extend(&undo, b, search_context_scratch(search), turn ? image : location,
                              turn ? location : image, policy, marked);
    }
    if (result != CETTA_UNIFY_OK)
        search_context_rollback(search, undo.mark);
    return result;
}
