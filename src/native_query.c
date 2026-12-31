#include "native_query.h"

#include "checked.h"
#include "dense_relation.h"
#include "match.h"
#include "native/kernel/kernel.h"
#include "relational_plan.h"
#include "shared_transition.h"
#include "space_match_scan.h"
#include "stats.h"
#include "term_universe.h"
#include "transform_core.h"

#include <stdlib.h>
#include <string.h>

enum {
    NATIVE_QUERY_TEMPLATE_NODES = 64u,
    NATIVE_QUERY_VARIABLES = 64u,
    NATIVE_QUERY_LEGS = 64u,
    NATIVE_QUERY_LEG_ARITY = 16u,
    NATIVE_QUERY_EFFECTS = 16u,
    /* The variables of one stored atom a one-way match may bind, and how
     * deep it follows the atom's terms. */
    NATIVE_QUERY_ATOM_VARIABLES = 32u,
    NATIVE_QUERY_ATOM_DEPTH = 64u,
    /* Instances handed to the dialect per call while only additions run. */
    NATIVE_QUERY_CHUNK = 4096u,
};

typedef enum {
    NATIVE_QUERY_NODE_CONSTANT = 0,
    NATIVE_QUERY_NODE_VARIABLE,
    NATIVE_QUERY_NODE_EXPRESSION,
} NativeQueryNodeKind;

/* A template in preorder: an expression node is followed by its children. */
typedef struct {
    NativeQueryNodeKind kind;
    CettaExprLen arity;
    /* A constant's interned id (effects) and its atom (answers). */
    AtomId id;
    Atom *atom;
    /* A variable's position among the plan's variables. */
    size_t slot;
} NativeQueryNode;

typedef struct {
    NativeQueryNode nodes[NATIVE_QUERY_TEMPLATE_NODES];
    size_t len;
    bool ground;
} NativeQueryTemplate;

/* The query's variables, in the order a solution's values follow. */
typedef struct {
    VarId ids[NATIVE_QUERY_VARIABLES];
    size_t len;
} NativeQueryVariables;

static size_t native_query_variable(const NativeQueryVariables *variables,
                                    VarId id) {
    for (size_t i = 0u; i < variables->len; i++) {
        if (var_id_eq(variables->ids[i], id))
            return i;
    }
    return SIZE_MAX;
}

bool cetta_native_query_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *reference = getenv("CETTA_NATIVE_QUERY_REFERENCE");
        enabled = !reference || !*reference || strcmp(reference, "0") == 0 ||
            strcmp(reference, "false") == 0 || strcmp(reference, "off") == 0;
    }
    return enabled != 0;
}

/* Every variable of the template is a variable of the plan; every other
 * leaf is a constant the term universe can hold. */
static bool native_query_compile_node(NativeQueryTemplate *template,
                                      const NativeQueryVariables *variables,
                                      TermUniverse *universe, Arena *arena,
                                      bool intern, Atom *atom) {
    if (!atom || template->len == NATIVE_QUERY_TEMPLATE_NODES)
        return false;
    NativeQueryNode *node = &template->nodes[template->len++];
    *node = (NativeQueryNode){.atom = atom};
    /* A ground part of the template, however deep, is one constant. */
    if (atom->kind == ATOM_EXPR && !atom_has_vars(atom)) {
        node->kind = NATIVE_QUERY_NODE_CONSTANT;
        if (!term_universe_atom_is_stable(atom))
            return false;
        if (intern) {
            node->id = term_universe_store_atom_id(universe, arena, atom);
            return node->id != CETTA_ATOM_ID_NONE;
        }
        return true;
    }
    switch (atom->kind) {
    case ATOM_VAR:
        template->ground = false;
        node->kind = NATIVE_QUERY_NODE_VARIABLE;
        node->slot = native_query_variable(variables, atom->var_id);
        return node->slot != SIZE_MAX;
    case ATOM_EXPR:
        node->kind = NATIVE_QUERY_NODE_EXPRESSION;
        node->arity = atom->expr.len;
        for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
            if (!native_query_compile_node(template, variables, universe,
                                           arena, intern, atom->expr.elems[i]))
                return false;
        }
        return true;
    default:
        node->kind = NATIVE_QUERY_NODE_CONSTANT;
        if (!term_universe_atom_is_stable(atom))
            return false;
        if (intern) {
            node->id = term_universe_store_atom_id(universe, arena, atom);
            return node->id != CETTA_ATOM_ID_NONE;
        }
        return true;
    }
}

static bool native_query_compile(NativeQueryTemplate *template,
                                 const NativeQueryVariables *variables,
                                 TermUniverse *universe, Arena *arena,
                                 bool intern, Atom *atom) {
    template->len = 0u;
    template->ground = true;
    return native_query_compile_node(template, variables, universe, arena,
                                     intern, atom);
}

/* ── Index nested loops ─────────────────────────────────────────────────
 * An acyclic query joins well one pattern at a time: each pattern, in an
 * order that reads bound variables first, asks the space's own indexes for
 * the atoms that may match its bound form, and its atoms bind the rest.  The
 * live space answers, so effects wait for the end of the enumeration. */

/* A pattern of the join: per element, the variable it binds or reads, or
 * the id of the atom it fixes (NONE when no stored atom can hold it). */
/* A column whose pattern holds variables inside a term: an atom's term there
 * is matched against it node by node. */
#define NATIVE_QUERY_NESTED (SIZE_MAX - 1u)

typedef struct {
    Atom *pattern;
    /* The space whose atoms the leg reads. */
    Space *space;
    CettaExprLen len;
    size_t slot[NATIVE_QUERY_LEG_ARITY];
    AtomId fixed[NATIVE_QUERY_LEG_ARITY];
    /* Per nested column, its pattern in preorder. */
    NativeQueryTemplate *nested[NATIVE_QUERY_LEG_ARITY];
    bool nested_any;
} NativeQueryLeg;

/* The keys a leg read afresh (CettaNativeQuery.afresh) was read under: at
 * each visit, the values of its columns that the legs before it bound,
 * each distinct key once. */
typedef struct {
    /* The leg's columns holding a variable bound before it, in order; and
     * per column, the first column holding its variable. */
    CettaExprIndex columns[NATIVE_QUERY_LEG_ARITY];
    size_t width;
    CettaExprIndex first[NATIVE_QUERY_LEG_ARITY];
    /* The keys met, WIDTH ids each, and an open-addressed index of their
     * positions, SIZE_MAX marking a free slot; and whether the leg was
     * read at all. */
    AtomId *ids;
    size_t len, cap;
    size_t *slots;
    size_t slot_cap;
    bool read;
} NativeQueryKeys;

typedef struct {
    Space *space;
    TermUniverse *universe;
    Arena *arena;
    /* The probes, each reset once its leg has its atoms, freed with the
     * query: none outlives it. */
    Arena probes;
    size_t order[NATIVE_QUERY_LEGS];
    size_t leg_count;
    AtomId values[NATIVE_QUERY_VARIABLES];
    bool bound[NATIVE_QUERY_VARIABLES];
    CettaRelationalVisit visit;
    void *context;
    uint64_t answers;
    /* A candidate atom the loops cannot read by ids: one holding a variable,
     * or a value whose equality is not its identity. */
    bool declined;
    /* Expression ids already known to be exact values: an open-addressed
     * set, CETTA_ATOM_ID_NONE marking a free slot. */
    AtomId *exact;
    size_t exact_cap;
    size_t exact_len;
    /* Atoms given as a list that a variable meets whole. */
    bool whole_atoms;
    /* The atoms and probes read, and how many a run that may give up reads
     * at most, 0 for any number (CettaNativeQuery.read_limit). */
    uint64_t read, read_limit;
    /* Per leg kept in a relation: whether atoms of the space may match it
     * too (0 not yet asked, 1 none, 2 some). */
    uint8_t kept_atoms[NATIVE_QUERY_LEGS];
    /* Per leg, the relation it reads (native_query_leg_form), found under
     * its space's dense epoch: 0 not yet looked for, 1 none, 2 FORMS. */
    uint8_t form_found[NATIVE_QUERY_LEGS];
    uint64_t form_epochs[NATIVE_QUERY_LEGS];
    SpaceDenseForm forms[NATIVE_QUERY_LEGS];
    /* Per depth: whether order[depth] is the leg of every visit, and the
     * visits sampled so far (native_query_loops_decide). */
    bool decided[NATIVE_QUERY_LEGS];
    uint8_t samples[NATIVE_QUERY_LEGS];
    /* Per depth: whether it was decided by legs meeting one atom each, a
     * premise native_query_order_keep checks at every visit. */
    bool tentative[NATIVE_QUERY_LEGS];
    /* The legs read afresh, and per leg the keys such a leg was read
     * under (native_query_afresh_prepare). */
    uint64_t afresh;
    NativeQueryKeys *keys;
    /* The query's legs, as many as it has patterns. */
    NativeQueryLeg legs[];
} NativeQueryLoops;

/* Loops with room for `legs` legs, cleared: a query clears its own legs,
 * not the most a query may have. */
static NativeQueryLoops *native_query_loops_new(size_t legs) {
    if (legs == 0u || legs > NATIVE_QUERY_LEGS)
        return NULL;
    return calloc(1u, sizeof(NativeQueryLoops) + legs * sizeof(NativeQueryLeg));
}

static size_t native_query_exact_slot(AtomId id, size_t cap) {
    return (size_t)(((uint64_t)id * UINT64_C(0x9e3779b97f4a7c15)) >> 32) &
        (cap - 1u);
}

static bool native_query_exact_known(const NativeQueryLoops *loops, AtomId id) {
    if (loops->exact_cap == 0u)
        return false;
    for (size_t slot = native_query_exact_slot(id, loops->exact_cap);;
         slot = (slot + 1u) & (loops->exact_cap - 1u)) {
        if (loops->exact[slot] == id)
            return true;
        if (loops->exact[slot] == CETTA_ATOM_ID_NONE)
            return false;
    }
}

/* Remember an expression known to be an exact value; the set doubles at half
 * load.  Without room it remembers nothing, which costs only a recheck. */
static void native_query_exact_note(NativeQueryLoops *loops, AtomId id) {
    if (loops->exact_len + 1u > loops->exact_cap / 2u) {
        size_t cap = loops->exact_cap ? loops->exact_cap * 2u : 64u;
        AtomId *grown = malloc(cap * sizeof(*grown));
        if (!grown)
            return;
        for (size_t slot = 0u; slot < cap; slot++)
            grown[slot] = CETTA_ATOM_ID_NONE;
        for (size_t old = 0u; old < loops->exact_cap; old++) {
            AtomId kept = loops->exact[old];
            if (kept == CETTA_ATOM_ID_NONE)
                continue;
            size_t slot = native_query_exact_slot(kept, cap);
            while (grown[slot] != CETTA_ATOM_ID_NONE)
                slot = (slot + 1u) & (cap - 1u);
            grown[slot] = kept;
        }
        free(loops->exact);
        loops->exact = grown;
        loops->exact_cap = cap;
    }
    size_t slot = native_query_exact_slot(id, loops->exact_cap);
    while (loops->exact[slot] != CETTA_ATOM_ID_NONE) {
        if (loops->exact[slot] == id)
            return;
        slot = (slot + 1u) & (loops->exact_cap - 1u);
    }
    loops->exact[slot] = id;
    loops->exact_len++;
}

/* The walks below keep their open expressions in a list, so that memory alone
 * limits how deep an atom may be.  A list begins inline and moves to the heap
 * when it is full; without room it stays as it is. */
enum { NATIVE_QUERY_OPEN = 16 };

static bool native_query_open_grow(void **open, const void *begun, size_t *cap,
                                   size_t size) {
    if (*cap > SIZE_MAX / 2u / size)
        return false;
    void *grown = realloc(*open == begun ? NULL : *open, *cap * 2u * size);
    if (!grown)
        return false;
    if (*open == begun)
        memcpy(grown, begun, *cap * size);
    *open = grown;
    *cap *= 2u;
    return true;
}

static CettaTermExactness native_query_exactness(const NativeQueryLoops *loops,
                                               AtomId id) {
    CettaTermExactness of = term_universe_exactness(loops->universe, id);
    return of == CETTA_TERM_EXACT_IF_PARTS && native_query_exact_known(loops, id)
        ? CETTA_TERM_EXACT : of;
}

/* Whether the atom an id names is equal only to itself: a symbol, an
 * integer, a truth value, a string, or a ground expression of them.  The
 * answer is no, too, when there is no memory to find out. */
static bool native_query_exact_value(NativeQueryLoops *loops, AtomId id) {
    CettaTermExactness root = native_query_exactness(loops, id);
    if (root != CETTA_TERM_EXACT_IF_PARTS)
        return root == CETTA_TERM_EXACT;
    typedef struct {
        AtomId id;
        CettaExprIndex next;
    } Open;
    Open begun[NATIVE_QUERY_OPEN];
    void *open = begun;
    size_t len = 1u, cap = NATIVE_QUERY_OPEN;
    begun[0] = (Open){.id = id};
    bool exact = true;
    while (exact && len != 0u) {
        Open *at = &((Open *)open)[len - 1u];
        if (at->next == tu_arity(loops->universe, at->id)) {
            native_query_exact_note(loops, at->id);
            len--;
            continue;
        }
        AtomId part = tu_child(loops->universe, at->id, at->next++);
        CettaTermExactness of = native_query_exactness(loops, part);
        if (of == CETTA_TERM_EXACT)
            continue;
        exact = of == CETTA_TERM_EXACT_IF_PARTS &&
            (len < cap || native_query_open_grow(&open, begun, &cap, sizeof(Open)));
        if (exact)
            ((Open *)open)[len++] = (Open){.id = part};
    }
    if (open != begun)
        free(open);
    return exact;
}

static bool native_query_add_variable(NativeQueryVariables *variables, VarId id) {
    if (native_query_variable(variables, id) != SIZE_MAX)
        return true;
    if (variables->len == NATIVE_QUERY_VARIABLES)
        return false;
    variables->ids[variables->len++] = id;
    return true;
}

/* A column pattern's variables, added to the query's in the order they
 * occur. */
static bool native_query_nested_variables(NativeQueryVariables *variables,
                                          Atom *atom) {
    typedef struct {
        Atom *atom;
        CettaExprIndex next;
        uint64_t begun;
    } Open;
    AtomPairMemory added = {0};
    Open begun[NATIVE_QUERY_OPEN];
    void *open = begun;
    size_t len = 0u, cap = NATIVE_QUERY_OPEN;
    bool complete = true;
    for (Atom *part = atom; complete;) {
        if (part->kind == ATOM_VAR) {
            complete = native_query_add_variable(variables, part->var_id);
        } else if (part->kind == ATOM_EXPR && atom_has_vars(part) &&
                   !atom_pair_memory_knows(&added, atom_pair(part, NULL))) {
            complete = len < cap ||
                native_query_open_grow(&open, begun, &cap, sizeof(Open));
            if (complete)
                ((Open *)open)[len++] = (Open){
                    .atom = part,
                    .begun = atom_pair_memory_begin(&added, part->expr.len),
                };
        }
        Open *at = open;
        for (at += len; len != 0u && at[-1].next == at[-1].atom->expr.len; at--, len--)
            atom_pair_memory_finish(&added, atom_pair(at[-1].atom, NULL), at[-1].begun);
        if (len == 0u)
            break;
        part = at[-1].atom->expr.elems[at[-1].next++];
    }
    if (open != begun)
        free(open);
    atom_pair_memory_end(&added);
    return complete;
}

/* A column whose pattern holds variables inside a term, compiled to its
 * preorder: every part it fixes is an atom equal only to itself. */
static bool native_query_nested_prepare(NativeQueryLoops *loops,
                                        NativeQueryVariables *variables,
                                        NativeQueryLeg *leg,
                                        CettaExprIndex column, Atom *item) {
    if (atom_structural_may_have_list_carrier(item) ||
        atom_structural_may_have_internal_tag(item))
        return false;
    NativeQueryTemplate *nested = arena_alloc(loops->arena, sizeof(*nested));
    if (!nested || !native_query_nested_variables(variables, item) ||
        !native_query_compile(nested, variables, loops->universe, loops->arena,
                              true, item))
        return false;
    for (size_t n = 0u; n < nested->len; n++) {
        if (nested->nodes[n].kind == NATIVE_QUERY_NODE_CONSTANT &&
            !atom_equals_only_itself(nested->nodes[n].atom))
            return false;
    }
    leg->nested[column] = nested;
    leg->slot[column] = NATIVE_QUERY_NESTED;
    leg->fixed[column] = CETTA_ATOM_ID_NONE;
    leg->nested_any = true;
    return true;
}

/* The legs of the patterns, and their variables; false when an element is
 * neither a variable, a ground exact atom, nor (where `nested` admits it) a
 * term holding variables whose fixed parts are exact atoms. */
static bool native_query_loops_prepare(NativeQueryLoops *loops,
                                       NativeQueryVariables *variables,
                                       Atom *const *patterns,
                                       Space *const *sources, size_t count,
                                       bool nested) {
    if (count > NATIVE_QUERY_LEGS)
        return false;
    for (size_t i = 0u; i < count; i++) {
        Atom *pattern = patterns[i];
        if (!pattern || pattern->kind != ATOM_EXPR || pattern->expr.len == 0u ||
            pattern->expr.len > NATIVE_QUERY_LEG_ARITY)
            return false;
        NativeQueryLeg *leg = &loops->legs[i];
        *leg = (NativeQueryLeg){
            .pattern = pattern, .len = pattern->expr.len,
            .space = sources ? sources[i] : loops->space,
        };
        for (CettaExprIndex c = 0u; c < pattern->expr.len; c++) {
            Atom *item = pattern->expr.elems[c];
            if (item->kind == ATOM_VAR) {
                size_t slot = native_query_variable(variables, item->var_id);
                if (slot == SIZE_MAX) {
                    if (variables->len == NATIVE_QUERY_VARIABLES)
                        return false;
                    slot = variables->len;
                    variables->ids[variables->len++] = item->var_id;
                }
                leg->slot[c] = slot;
                continue;
            }
            if (item->kind == ATOM_EXPR && atom_has_vars(item)) {
                if (!nested ||
                    !native_query_nested_prepare(loops, variables, leg, c, item))
                    return false;
                continue;
            }
            if (atom_has_vars(item) || !atom_equals_only_itself(item))
                return false;
            leg->slot[c] = SIZE_MAX;
            /* Stored, not only looked up: an atom holding variables may match
             * a ground atom no fact holds, which then has no id to compare. */
            leg->fixed[c] = term_universe_store_atom_id(loops->universe, NULL,
                                                        item);
        }
    }
    loops->leg_count = count;
    /* Read first the leg most fixed by atoms and bound variables. */
    bool used[NATIVE_QUERY_LEGS] = {false};
    bool bound[NATIVE_QUERY_VARIABLES] = {false};
    for (size_t depth = 0u; depth < count; depth++) {
        size_t best = SIZE_MAX;
        size_t best_fixed = 0u;
        for (size_t i = 0u; i < count; i++) {
            if (used[i])
                continue;
            size_t fixed = 0u;
            for (CettaExprIndex c = 0u; c < loops->legs[i].len; c++) {
                size_t slot = loops->legs[i].slot[c];
                fixed += slot == SIZE_MAX || slot == NATIVE_QUERY_NESTED ||
                    bound[slot];
            }
            if (best == SIZE_MAX || fixed > best_fixed) {
                best = i;
                best_fixed = fixed;
            }
        }
        used[best] = true;
        loops->order[depth] = best;
        for (CettaExprIndex c = 0u; c < loops->legs[best].len; c++) {
            size_t slot = loops->legs[best].slot[c];
            if (slot == NATIVE_QUERY_NESTED) {
                const NativeQueryTemplate *nested = loops->legs[best].nested[c];
                for (size_t n = 0u; n < nested->len; n++) {
                    if (nested->nodes[n].kind == NATIVE_QUERY_NODE_VARIABLE)
                        bound[nested->nodes[n].slot] = true;
                }
            } else if (slot != SIZE_MAX) {
                bound[slot] = true;
            }
        }
    }
    return true;
}

/* A stored atom's variables, as a one-way match binds them: each variable's
 * id in the universe and the ground value it took. */
typedef struct {
    AtomId vars[NATIVE_QUERY_ATOM_VARIABLES];
    AtomId values[NATIVE_QUERY_ATOM_VARIABLES];
    size_t len;
} NativeQueryAtomBindings;

/* Match a stored term that may hold variables against a ground value,
 * binding the term's variables.  It is unification with a ground term,
 * which binds nothing in that term, so no occurs check is needed.  False
 * when they differ, or with *FULL when the bindings outgrow their room. */
static bool native_query_match_ground(const TermUniverse *universe,
                                      AtomId pattern, AtomId value,
                                      NativeQueryAtomBindings *bindings,
                                      AtomPairMemory *matches,
                                      unsigned depth, bool *full) {
    if (pattern == value)
        return true;
    const CettaTermHdr *header = tu_hdr(universe, pattern);
    if (!header)
        return false;
    if (header->tag == ATOM_VAR) {
        for (size_t i = 0u; i < bindings->len; i++) {
            if (bindings->vars[i] == pattern)
                return bindings->values[i] == value;
        }
        if (bindings->len == NATIVE_QUERY_ATOM_VARIABLES) {
            *full = true;
            return false;
        }
        bindings->vars[bindings->len] = pattern;
        bindings->values[bindings->len++] = value;
        return true;
    }
    /* Ground atoms equal only by their ids, and those differ. */
    if (header->tag != ATOM_EXPR || !tu_has_vars(universe, pattern))
        return false;
    /* A carrier holding a variable (an open list) meets lists its encoding
     * does not spell: not decided here. */
    if (depth == NATIVE_QUERY_ATOM_DEPTH || tu_is_carrier(universe, pattern)) {
        *full = true;
        return false;
    }
    const CettaTermHdr *ground = tu_hdr(universe, value);
    CettaExprLen arity = tu_arity(universe, pattern);
    if (!ground || ground->tag != ATOM_EXPR ||
        tu_arity(universe, value) != arity)
        return false;
    const AtomPair pair = {.left = (uint64_t)pattern + 1u, .right = value};
    if (atom_pair_memory_knows(matches, pair))
        return true;
    uint64_t begun = atom_pair_memory_begin(matches, arity);
    for (CettaExprIndex c = 0u; c < arity; c++) {
        if (!native_query_match_ground(universe, tu_child(universe, pattern, c),
                                       tu_child(universe, value, c), bindings,
                                       matches, depth + 1u, full))
            return false;
    }
    atom_pair_memory_finish(matches, pair, begun);
    return true;
}

/* A stored term under a one-way match's bindings, interned: NONE while a
 * variable of it is unbound. */
static AtomId native_query_atom_instance(TermUniverse *universe, AtomId pattern,
                                        const NativeQueryAtomBindings *bindings,
                                        AtomPairMemory *instances,
                                        unsigned depth) {
    const CettaTermHdr *header = tu_hdr(universe, pattern);
    if (!header)
        return CETTA_ATOM_ID_NONE;
    if (header->tag == ATOM_VAR) {
        for (size_t i = 0u; i < bindings->len; i++) {
            if (bindings->vars[i] == pattern)
                return bindings->values[i];
        }
        return CETTA_ATOM_ID_NONE;
    }
    if (header->tag != ATOM_EXPR || !tu_has_vars(universe, pattern))
        return pattern;
    CettaExprLen arity = tu_arity(universe, pattern);
    if (depth == NATIVE_QUERY_ATOM_DEPTH || arity > NATIVE_QUERY_TEMPLATE_NODES)
        return CETTA_ATOM_ID_NONE;
    const AtomPair part = {.left = (uint64_t)pattern + 1u};
    const AtomPairKept *kept = atom_pair_memory_recall(instances, part);
    if (kept)
        return (AtomId)kept->result;
    uint64_t begun = atom_pair_memory_begin(instances, arity);
    AtomId children[NATIVE_QUERY_TEMPLATE_NODES];
    for (CettaExprIndex c = 0u; c < arity; c++) {
        children[c] = native_query_atom_instance(
            universe, tu_child(universe, pattern, c), bindings, instances,
            depth + 1u);
        if (children[c] == CETTA_ATOM_ID_NONE)
            return CETTA_ATOM_ID_NONE;
    }
    AtomId instance = tu_expr_from_ids(universe, children, arity);
    if (instance != CETTA_ATOM_ID_NONE)
        atom_pair_memory_finish_with(instances, part, begun, instance);
    return instance;
}

/* A ground atom's term in a nested column against the column's pattern,
 * from node *NODE on: every part the pattern fixes is the term's there, by
 * id, and every variable takes the term's subterm there, which must be
 * equal only to itself; a variable bound before must meet the same
 * subterm.  Each variable it binds is listed in FRESH.  A subterm that is
 * not such a value declines the query.
 *
 * The pattern's nodes are in preorder, so the subterms still to meet form
 * a stack with the next one on top: each node meets the top subterm, and an
 * expression puts its children back in order.  Each pending subterm is
 * that of a node not yet met, so a pattern of at most
 * NATIVE_QUERY_TEMPLATE_NODES nodes leaves at most that many pending. */
static bool native_query_nested_match(NativeQueryLoops *loops,
                                      const NativeQueryTemplate *pattern,
                                      size_t *node, AtomId term,
                                      size_t *fresh, size_t *fresh_len) {
    const TermUniverse *universe = loops->universe;
    AtomId pending[NATIVE_QUERY_TEMPLATE_NODES];
    size_t depth = 0u, next = *node, listed = *fresh_len;
    bool matched = true;
    pending[depth++] = term;
    while (matched && depth != 0u) {
        AtomId subterm = pending[--depth];
        const NativeQueryNode *at = &pattern->nodes[next++];
        switch (at->kind) {
        case NATIVE_QUERY_NODE_CONSTANT:
            matched = subterm == at->id;
            break;
        case NATIVE_QUERY_NODE_VARIABLE:
            if (loops->bound[at->slot]) {
                matched = loops->values[at->slot] == subterm;
            } else if (!native_query_exact_value(loops, subterm)) {
                loops->declined = true;
                matched = false;
            } else {
                loops->values[at->slot] = subterm;
                loops->bound[at->slot] = true;
                fresh[listed++] = at->slot;
            }
            break;
        case NATIVE_QUERY_NODE_EXPRESSION: {
            /* A term kept only in decoded form is not read by ids, and a
             * private carrier's logical shape is not its encoding. */
            const CettaTermHdr *header = tu_hdr(universe, subterm);
            if (!header) {
                loops->declined = true;
                matched = false;
            } else if (header->tag != ATOM_EXPR ||
                       tu_arity(universe, subterm) != at->arity) {
                matched = false;
            } else if (at->arity != 0u &&
                       tu_internal_tag(universe,
                                       tu_child(universe, subterm, 0u)) != 0) {
                loops->declined = true;
                matched = false;
            } else {
                for (CettaExprIndex c = at->arity; c-- > 0u;)
                    pending[depth++] = tu_child(universe, subterm, c);
            }
            break;
        }
        default:
            matched = false;
            break;
        }
    }
    *node = next;
    *fresh_len = listed;
    return matched;
}

/* A nested column's pattern from node *NODE on, the variables bound so far
 * standing for their values: a probe the space's indexes select by. */
static Atom *native_query_nested_probe(NativeQueryLoops *loops,
                                       const NativeQueryTemplate *pattern,
                                       size_t *node) {
    const NativeQueryNode *at = &pattern->nodes[(*node)++];
    if (at->kind == NATIVE_QUERY_NODE_CONSTANT)
        return at->atom;
    if (at->kind == NATIVE_QUERY_NODE_VARIABLE)
        return loops->bound[at->slot]
            ? term_universe_view_atom(loops->universe, &loops->probes,
                                      loops->values[at->slot])
            : at->atom;
    Atom *children[NATIVE_QUERY_TEMPLATE_NODES];
    for (CettaExprLen c = 0u; c < at->arity; c++) {
        children[c] = native_query_nested_probe(loops, pattern, node);
        if (!children[c])
            return NULL;
    }
    return atom_expr(&loops->probes, children, at->arity);
}

static bool native_query_loops_leg(NativeQueryLoops *loops, size_t depth);

/* An atom holding variables meets the leg one way.  Each column the leg
 * fixes or has bound is ground, and the atom's column must match it,
 * binding the atom's variables; each column the leg leaves free takes the
 * atom's column under those bindings, which must come out ground and equal
 * only to itself.  An atom that leaves a free column open declines the
 * query: its answer would hold a variable, which flat bindings cannot
 * carry. */
static bool native_query_open_atom(NativeQueryLoops *loops,
                                  const NativeQueryLeg *leg, AtomId atom_id,
                                  size_t depth) {
    NativeQueryAtomBindings bindings;
    bindings.len = 0u;
    bool full = false;
    for (CettaExprIndex c = 0u; c < leg->len; c++) {
        size_t slot = leg->slot[c];
        AtomId value = slot == SIZE_MAX ? leg->fixed[c]
            : loops->bound[slot] ? loops->values[slot] : CETTA_ATOM_ID_NONE;
        if (value == CETTA_ATOM_ID_NONE)
            continue;
        AtomPairMemory matches = {0};
        bool matched = native_query_match_ground(
            loops->universe, tu_child(loops->universe, atom_id, c), value,
            &bindings, &matches, 0u, &full);
        atom_pair_memory_end(&matches);
        if (!matched) {
            if (!full)
                return true;
            loops->declined = true;
            return false;
        }
    }
    size_t fresh[NATIVE_QUERY_LEG_ARITY];
    size_t fresh_len = 0u;
    bool ok = true;
    bool matched = true;
    for (CettaExprIndex c = 0u; matched && c < leg->len; c++) {
        size_t slot = leg->slot[c];
        if (slot == SIZE_MAX)
            continue;
        bool own = false;
        for (size_t i = 0u; i < fresh_len; i++)
            own = own || fresh[i] == slot;
        if (loops->bound[slot] && !own)
            continue;
        AtomPairMemory instances = {0};
        AtomId value = native_query_atom_instance(
            loops->universe, tu_child(loops->universe, atom_id, c), &bindings,
            &instances, 0u);
        atom_pair_memory_end(&instances);
        if (value == CETTA_ATOM_ID_NONE ||
            !native_query_exact_value(loops, value)) {
            loops->declined = true;
            ok = false;
            matched = false;
        } else if (own) {
            /* The leg repeats the variable: the atom's columns must agree. */
            matched = loops->values[slot] == value;
        } else {
            loops->values[slot] = value;
            loops->bound[slot] = true;
            fresh[fresh_len++] = slot;
        }
    }
    if (matched)
        ok = native_query_loops_leg(loops, depth + 1u);
    for (size_t i = 0u; i < fresh_len; i++)
        loops->bound[fresh[i]] = false;
    return ok;
}

/* The relation a leg reads when its space keeps its head's facts in one: a
 * leg (h x1 ... xk) whose head is fixed, of the relation's columns.  Kept
 * per leg while its space's dense epoch stands: the relation's place moves
 * only with the epoch. */
static bool native_query_leg_form(NativeQueryLoops *loops,
                                  const NativeQueryLeg *leg,
                                  SpaceDenseForm *form) {
    size_t index = (size_t)(leg - loops->legs);
    uint64_t epoch = space_dense_epoch(leg->space);
    if (cetta_shared_transition_scope_active())
        return false;
    if (loops->form_found[index] != 0u && loops->form_epochs[index] == epoch) {
        *form = loops->forms[index];
        return loops->form_found[index] == 2u;
    }
    /* A nested column meets only a column that may hold expressions. */
    bool found = leg->len >= 2u && leg->len <= CETTA_TUPLE_MAX_ARITY + 1u &&
        leg->slot[0] == SIZE_MAX &&
        leg->fixed[0] != CETTA_ATOM_ID_NONE &&
        tu_kind(loops->universe, leg->fixed[0]) == ATOM_SYMBOL &&
        space_dense_form(leg->space, tu_sym(loops->universe, leg->fixed[0]),
                         form) &&
        (CettaExprLen)form->arity + 1u == leg->len &&
        (!leg->nested_any || form->deep);
    loops->form_found[index] = found ? 2u : 1u;
    loops->form_epochs[index] = epoch;
    if (found)
        loops->forms[index] = *form;
    return found;
}

enum { NATIVE_QUERY_INLINE_FACTS = 32u };

/* Facts of a relation, ARITY ids each. */
typedef struct {
    CettaDenseId inline_items[NATIVE_QUERY_INLINE_FACTS];
    CettaDenseId *items;
    size_t len, cap;
    uint32_t arity;
    bool failed;
} NativeQueryFacts;

static void native_query_facts_init(NativeQueryFacts *facts, uint32_t arity) {
    facts->items = facts->inline_items;
    facts->len = 0u;
    facts->cap = NATIVE_QUERY_INLINE_FACTS;
    facts->arity = arity;
    facts->failed = false;
}

static void native_query_facts_free(NativeQueryFacts *facts) {
    if (facts->items != facts->inline_items)
        free(facts->items);
}

static size_t native_query_facts_count(const NativeQueryFacts *facts) {
    return facts->arity ? facts->len / facts->arity : 0u;
}

static bool native_query_facts_push(void *context, const CettaDenseId *tuple) {
    NativeQueryFacts *facts = context;
    if (facts->len + facts->arity > facts->cap) {
        size_t cap = facts->cap * 2u;
        CettaDenseId *items = facts->items == facts->inline_items
            ? malloc(cap * sizeof(*items))
            : realloc(facts->items, cap * sizeof(*items));
        if (!items) {
            facts->failed = true;
            return false;
        }
        if (facts->items == facts->inline_items)
            memcpy(items, facts->inline_items, facts->len * sizeof(*items));
        facts->items = items;
        facts->cap = cap;
    }
    memcpy(facts->items + facts->len, tuple, facts->arity * sizeof(*tuple));
    facts->len += facts->arity;
    return true;
}

/* The columns the leg's fixed and bound places select in FIXED, one per
 * column of the relation; false when an atom no fact holds selects
 * nothing. */
static bool native_query_kept_columns(const NativeQueryLoops *loops,
                                      const NativeQueryLeg *leg,
                                      CettaDenseId *fixed) {
    for (CettaExprIndex c = 1u; c < leg->len; c++) {
        size_t slot = leg->slot[c];
        fixed[c - 1u] = CETTA_DENSE_ANY;
        if (slot == SIZE_MAX) {
            if (leg->fixed[c] == CETTA_ATOM_ID_NONE)
                return false;
            fixed[c - 1u] = leg->fixed[c];
        } else if (slot != NATIVE_QUERY_NESTED && loops->bound[slot]) {
            fixed[c - 1u] = loops->values[slot];
        }
    }
    return true;
}

/* The facts of FORM the leg's fixed and bound columns select, taken before
 * any is visited: a visit's effects may change the relation. */
static bool native_query_kept_select(const NativeQueryLoops *loops,
                                     const NativeQueryLeg *leg,
                                     SpaceDenseForm form,
                                     NativeQueryFacts *facts) {
    if (form.bits)
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_NATIVE_QUERY_BITS_LEG);
    CettaDenseId fixed[CETTA_TUPLE_MAX_ARITY];
    if (!native_query_kept_columns(loops, leg, fixed))
        return true;
    return space_dense_form_each(form, fixed, native_query_facts_push,
                                 facts) &&
           !facts->failed;
}

/* Visit the selected facts as atoms (h c1 ... ck) of the leg. */
static bool native_query_kept_visit(NativeQueryLoops *loops,
                                    const NativeQueryLeg *leg,
                                    const NativeQueryFacts *facts,
                                    size_t depth) {
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_NATIVE_QUERY_LOOP_OCCURRENCE,
                            native_query_facts_count(facts));
    loops->read += native_query_facts_count(facts) + 1u;
    bool ok = true;
    for (size_t i = 0u; ok && i < facts->len; i += facts->arity) {
        const CettaDenseId *tuple = facts->items + i;
        size_t fresh[NATIVE_QUERY_VARIABLES];
        size_t fresh_len = 0u;
        bool matched = true;
        for (CettaExprIndex c = 1u; matched && c < leg->len; c++) {
            size_t slot = leg->slot[c];
            AtomId column = (AtomId)tuple[c - 1u];
            if (slot == SIZE_MAX)
                continue;
            /* A nested column matches the column's term, as an atom's. */
            if (slot == NATIVE_QUERY_NESTED) {
                size_t node = 0u;
                matched = native_query_nested_match(loops, leg->nested[c],
                                                    &node, column, fresh,
                                                    &fresh_len);
                ok = !loops->declined;
                continue;
            }
            if (loops->bound[slot]) {
                matched = loops->values[slot] == column;
            } else {
                loops->values[slot] = column;
                loops->bound[slot] = true;
                fresh[fresh_len++] = slot;
            }
        }
        if (matched && ok)
            ok = native_query_loops_leg(loops, depth + 1u);
        for (size_t f = 0u; f < fresh_len; f++)
            loops->bound[fresh[f]] = false;
    }
    return ok;
}

/* Whether atoms of the space may match a leg kept in a relation besides its
 * facts.  Asked once a query: no effect is made while its loops run. */
static bool native_query_kept_atoms(NativeQueryLoops *loops, size_t leg) {
    if (loops->kept_atoms[leg] == 0u) {
        /* A head none of whose facts is an atom, in a space with no open atom,
         * answers at once; the candidates would demand a full index. */
        const NativeQueryLeg *l = &loops->legs[leg];
        if (space_dense_head_occurrences_absent(l->space,
                                         tu_sym(loops->universe, l->fixed[0]))) {
            loops->kept_atoms[leg] = 1u;
            return false;
        }
        CettaIndex *atom_indices = NULL;
        space_dense_reading_begin();
        CettaIndex count = space_match_candidates64(
            l->space, l->pattern, &atom_indices);
        space_dense_reading_end();
        free(atom_indices);
        loops->kept_atoms[leg] = count != 0u ? 2u : 1u;
    }
    return loops->kept_atoms[leg] == 2u;
}

/* The candidate atoms of LEG under the bindings in hand, which fix every
 * atom the leg names: a flat leg asks its space by the ids of its columns
 * (space_match_candidates_ids64), and a leg the ids do not answer asks by
 * its pattern, each bound variable standing for its value.  False when the
 * probe cannot be made. */
static bool native_query_leg_atoms(NativeQueryLoops *loops,
                                  const NativeQueryLeg *leg,
                                  CettaIndex **atom_indices, CettaIndex *count) {
    if (!leg->nested_any && leg->slot[0] == SIZE_MAX) {
        AtomId columns[NATIVE_QUERY_LEG_ARITY];
        for (CettaExprIndex c = 0u; c < leg->len; c++) {
            size_t slot = leg->slot[c];
            columns[c] = slot == SIZE_MAX ? leg->fixed[c]
                : loops->bound[slot] ? loops->values[slot]
                : CETTA_ATOM_ID_NONE;
        }
        if (space_match_candidates_ids64(leg->space, loops->universe, columns,
                                         leg->len, atom_indices, count)) {
            loops->read += (uint64_t)*count + 1u;
            return true;
        }
    }
    ArenaMark mark = arena_mark(&loops->probes);
    Atom **elements =
        arena_alloc(&loops->probes, sizeof(*elements) * leg->len);
    if (!elements)
        return false;
    for (CettaExprIndex c = 0u; c < leg->len; c++) {
        size_t slot = leg->slot[c];
        size_t node = 0u;
        elements[c] = slot == NATIVE_QUERY_NESTED
            ? native_query_nested_probe(loops, leg->nested[c], &node)
            : slot != SIZE_MAX && loops->bound[slot]
            /* A probe lives as long as its leg's atoms: a bound value is a
             * view in the probes' arena, which the universe keeps no copy
             * of. */
            ? term_universe_view_atom(loops->universe, &loops->probes,
                                      loops->values[slot])
            : leg->pattern->expr.elems[c];
        if (!elements[c]) {
            arena_reset(&loops->probes, mark);
            return false;
        }
    }
    Atom *probe = atom_expr(&loops->probes, elements, leg->len);
    *count = probe ? space_match_candidates64(leg->space, probe, atom_indices) : 0u;
    loops->read += (uint64_t)*count + 1u;
    arena_reset(&loops->probes, mark);
    return probe != NULL;
}

#define NATIVE_QUERY_NO_COUNT ((CettaIndex)-1)

/* How many candidate atoms LEG's probe under the bindings in hand meets
 * (native_query_leg_atoms): none when a column fixes an atom no fact holds;
 * NATIVE_QUERY_NO_COUNT when the probe cannot be made. */
static CettaIndex native_query_leg_candidates(NativeQueryLoops *loops,
                                              const NativeQueryLeg *leg) {
    for (CettaExprIndex c = 0u; c < leg->len; c++) {
        if (leg->slot[c] == SIZE_MAX && leg->fixed[c] == CETTA_ATOM_ID_NONE)
            return 0u;
    }
    CettaIndex *atom_indices = NULL;
    CettaIndex count = 0u;
    if (!native_query_leg_atoms(loops, leg, &atom_indices, &count))
        return NATIVE_QUERY_NO_COUNT;
    /* An atom holding a variable binds the leg's variables to open values,
     * which every later leg then meets by unification: such a leg counts
     * nothing, and is never preferred for its count.  The first sixteen
     * candidates tell, as a head's atoms are ground or open alike. */
    bool open = false;
    for (CettaIndex r = 0u; !open && count != NATIVE_QUERY_NO_COUNT &&
         r < count && r < 16u; r++) {
        const CettaTermHdr *hdr = tu_hdr(
            loops->universe,
            space_match_candidate_atom_id_at64(leg->space, atom_indices[r]));
        open = !hdr || (hdr->aux32 & CETTA_TERM_HDR_HAS_VARS) != 0u;
    }
    free(atom_indices);
    if (count != NATIVE_QUERY_NO_COUNT)
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_NATIVE_QUERY_LOOP_OCCURRENCE,
                                count);
    return open ? NATIVE_QUERY_NO_COUNT : count;
}

static bool native_query_kept_atoms(NativeQueryLoops *loops, size_t leg);

/* The atoms leg INDEX meets under the bindings in hand.  A leg kept in a
 * relation counts the facts its fixed and bound columns select, which reads
 * no atom, and the atoms besides them when its space keeps copies of the
 * head's facts as atoms. */
static CettaIndex native_query_leg_count(NativeQueryLoops *loops,
                                         size_t index) {
    const NativeQueryLeg *leg = &loops->legs[index];
    SpaceDenseForm form;
    if (!native_query_leg_form(loops, leg, &form))
        return native_query_leg_candidates(loops, leg);
    CettaDenseId fixed[CETTA_TUPLE_MAX_ARITY];
    /* An atom no fact holds selects nothing. */
    if (!native_query_kept_columns(loops, leg, fixed))
        return 0u;
    uint64_t facts = space_dense_form_count(form, fixed);
    if (native_query_kept_atoms(loops, index)) {
        CettaIndex atom_count = native_query_leg_candidates(loops, leg);
        if (atom_count == NATIVE_QUERY_NO_COUNT)
            return NATIVE_QUERY_NO_COUNT;
        facts += atom_count;
    }
    return facts >= (uint64_t)NATIVE_QUERY_NO_COUNT
        ? NATIVE_QUERY_NO_COUNT - 1u : (CettaIndex)facts;
}

/* Whether legs A and B meet alike under the bindings in hand: the same
 * space and head, atoms in the same columns, and variables bound and free
 * in the same columns, whatever atoms besides the head they fix. */
static bool native_query_legs_alike(const NativeQueryLoops *loops,
                                    const NativeQueryLeg *a,
                                    const NativeQueryLeg *b) {
    if (a->space != b->space || a->len != b->len || a->nested_any ||
        b->nested_any)
        return false;
    for (CettaExprIndex c = 0u; c < a->len; c++) {
        size_t slot_a = a->slot[c];
        size_t slot_b = b->slot[c];
        if ((slot_a == SIZE_MAX) != (slot_b == SIZE_MAX))
            return false;
        if (slot_a == SIZE_MAX) {
            if (c == 0u && a->fixed[0] != b->fixed[0])
                return false;
        } else if (loops->bound[slot_a] != loops->bound[slot_b]) {
            return false;
        }
    }
    return true;
}

/* Visits a depth's probes may sample before its order is decided. */
#define NATIVE_QUERY_ORDER_SAMPLES 8u

static bool native_query_kept_atoms(NativeQueryLoops *loops, size_t leg);

/* Whether legs A and B leave the same variables unbound: whichever is read,
 * the depths below see the same bindings. */
static bool native_query_legs_bind_alike(const NativeQueryLoops *loops,
                                         const NativeQueryLeg *a,
                                         const NativeQueryLeg *b) {
    const NativeQueryLeg *legs[2] = {a, b};
    for (size_t side = 0u; side < 2u; side++) {
        const NativeQueryLeg *leg = legs[side];
        const NativeQueryLeg *other = legs[1u - side];
        for (CettaExprIndex c = 0u; c < leg->len; c++) {
            size_t slot = leg->slot[c];
            if (slot == SIZE_MAX || slot == NATIVE_QUERY_NESTED ||
                loops->bound[slot])
                continue;
            bool held = false;
            for (CettaExprIndex d = 0u; d < other->len && !held; d++)
                held = other->slot[d] == slot;
            if (!held)
                return false;
        }
    }
    return true;
}

/* Tied legs all kept in relations, with no copies as atoms, that leave the same
 * variables unbound are chosen again at every visit: their counts are
 * cheap, each visit reads the leg meeting the fewest atoms and tests its
 * answers against the others (generic join), and the depths below keep
 * their decisions, since they see the same bindings either way.  A choice
 * kept from the first visit pays, on skewed data, the large leg of every
 * visit that meets it: on a star, the hub's degree at each of its edges. */
static bool native_query_tied_per_visit(NativeQueryLoops *loops,
                                        const size_t *tied, size_t tied_len) {
    if (tied_len < 2u)
        return false;
    const NativeQueryLeg *first = &loops->legs[loops->order[tied[0]]];
    for (size_t t = 0u; t < tied_len; t++) {
        size_t index = loops->order[tied[t]];
        const NativeQueryLeg *leg = &loops->legs[index];
        SpaceDenseForm form;
        if (!native_query_leg_form(loops, leg, &form) ||
            native_query_kept_atoms(loops, index))
            return false;
        if (t > 0u && !native_query_legs_bind_alike(loops, first, leg))
            return false;
    }
    return true;
}

/* The leg the loops read at DEPTH, of those no shallower depth reads.  It
 * is one most fixed by atoms and bound variables, as
 * native_query_loops_prepare orders them; among several fixed alike, each
 * visit probes them under the bindings in hand (native_query_leg_count:
 * a leg kept in a relation counts its facts).  A probe meeting no atom means the
 * visit answers nothing.  A probe meeting fewer atoms than every other's
 * decides: its leg is the leg of every later visit, and each deeper depth
 * decides again.  Otherwise the visit reads the first of them, which
 * NATIVE_QUERY_ORDER_SAMPLES such visits decide.  A leg alike one already
 * probed (native_query_legs_alike) takes its count.  A leg holding a nested
 * column keeps the first.  False when the visit answers nothing. */
static bool native_query_loops_decide(NativeQueryLoops *loops, size_t depth) {
    size_t tied[NATIVE_QUERY_LEGS];
    size_t tied_len = 0u;
    size_t most = 0u;
    bool probe = true;
    for (size_t at = depth; at < loops->leg_count; at++) {
        const NativeQueryLeg *leg = &loops->legs[loops->order[at]];
        size_t fixed = 0u;
        for (CettaExprIndex c = 0u; c < leg->len; c++) {
            size_t slot = leg->slot[c];
            fixed += slot == SIZE_MAX || slot == NATIVE_QUERY_NESTED ||
                loops->bound[slot];
        }
        if (tied_len > 0u && fixed < most)
            continue;
        if (fixed > most)
            tied_len = 0u;
        most = fixed;
        tied[tied_len++] = at;
        probe = probe && !leg->nested_any;
    }
    size_t best = tied_len > 0u ? tied[0] : depth;
    bool clear = !probe || tied_len < 2u;
    bool single = false;
    bool per_visit = !clear && native_query_tied_per_visit(loops, tied, tied_len);
    if (!clear) {
        CettaIndex fewest = NATIVE_QUERY_NO_COUNT;
        CettaIndex next = NATIVE_QUERY_NO_COUNT;
        CettaIndex counts[NATIVE_QUERY_LEGS];
        for (size_t t = 0u; t < tied_len; t++) {
            /* A leg alike one probed this visit meets as many atoms. */
            size_t alike = t;
            for (size_t u = 0u; alike == t && u < t; u++) {
                if (native_query_legs_alike(
                        loops, &loops->legs[loops->order[tied[u]]],
                        &loops->legs[loops->order[tied[t]]]))
                    alike = u;
            }
            CettaIndex count = alike < t
                ? counts[alike]
                : native_query_leg_count(loops, loops->order[tied[t]]);
            counts[t] = count;
            if (count == 0u)
                return false;
            if (count < fewest) {
                next = fewest;
                fewest = count;
                best = tied[t];
            } else if (count < next) {
                next = count;
            }
            /* No leg does better than one atom short of none: the probes
             * stop, and the leg is kept while it meets one atom. */
            if (fewest <= 1u)
                break;
        }
        if (per_visit) {
            if (best != depth) {
                size_t chosen = loops->order[best];
                loops->order[best] = loops->order[depth];
                loops->order[depth] = chosen;
            }
            loops->decided[depth] = false;
            loops->tentative[depth] = false;
            return true;
        }
        /* A leg meeting one atom: as good as any, while it meets one atom
         * (native_query_order_keep). */
        single = fewest <= 1u;
        clear = fewest < next || single ||
            ++loops->samples[depth] >= NATIVE_QUERY_ORDER_SAMPLES;
        if (!clear)
            best = tied[0];
    }
    if (best != depth) {
        size_t chosen = loops->order[best];
        loops->order[best] = loops->order[depth];
        loops->order[depth] = chosen;
        for (size_t deeper = depth + 1u; deeper < loops->leg_count; deeper++) {
            loops->decided[deeper] = false;
            loops->tentative[deeper] = false;
            loops->samples[deeper] = 0u;
        }
    }
    loops->decided[depth] = clear;
    loops->tentative[depth] = clear && single;
    return true;
}

/* Join orders the loops decided, by the shape of their query: the legs'
 * spaces and heads, the columns an atom fixes and the variables, numbered
 * as the legs first read them; queries differing in their constants alone
 * share an order, as a prepared statement does.
 * A query of a remembered shape starts from its order, which answers as
 * any order does; one execution in NATIVE_QUERY_ORDER_REFRESH samples
 * again, as the atoms change.  Two shapes meeting in one entry cost an
 * order, never an answer. */
#define NATIVE_QUERY_ORDER_MEMO 64u
#define NATIVE_QUERY_ORDER_REFRESH 64u

typedef struct {
    uint64_t shape;
    uint32_t uses;
    size_t leg_count;
    uint8_t order[NATIVE_QUERY_LEGS];
    bool decided[NATIVE_QUERY_LEGS];
    bool tentative[NATIVE_QUERY_LEGS];
} NativeQueryOrderMemo;

static _Thread_local NativeQueryOrderMemo
    native_query_order_memo[NATIVE_QUERY_ORDER_MEMO];

static uint64_t native_query_order_mix(uint64_t h, uint64_t v) {
    h ^= v + UINT64_C(0x9e3779b97f4a7c15) + (h << 6) + (h >> 2);
    return h;
}

/* The loops' shape, and their remembered order when one is; zero for one
 * leg, which has no order to choose. */
static uint64_t native_query_order_recall(NativeQueryLoops *loops) {
    if (loops->leg_count < 2u) {
        loops->decided[0] = true;
        return 0u;
    }
    uint64_t shape = native_query_order_mix(0u, loops->leg_count);
    for (size_t i = 0u; i < loops->leg_count; i++) {
        const NativeQueryLeg *leg = &loops->legs[i];
        shape = native_query_order_mix(shape, (uint64_t)(uintptr_t)leg->space);
        shape = native_query_order_mix(shape, leg->len);
        for (CettaExprIndex c = 0u; c < leg->len; c++) {
            size_t slot = leg->slot[c];
            shape = native_query_order_mix(
                shape, slot == SIZE_MAX ? (c == 0u ? ((uint64_t)leg->fixed[c] << 2) | 1u : 1u)
                     : slot == NATIVE_QUERY_NESTED
                         ? ((uint64_t)leg->nested[c]->len << 2) | 2u
                         : ((uint64_t)slot << 2) | 3u);
        }
    }
    shape |= 1u;
    NativeQueryOrderMemo *memo =
        &native_query_order_memo[shape % NATIVE_QUERY_ORDER_MEMO];
    if (memo->shape == shape && memo->leg_count == loops->leg_count &&
        ++memo->uses % NATIVE_QUERY_ORDER_REFRESH != 0u) {
        for (size_t depth = 0u; depth < loops->leg_count; depth++) {
            loops->order[depth] = memo->order[depth];
            loops->decided[depth] = memo->decided[depth];
            loops->tentative[depth] = memo->tentative[depth];
        }
    }
    return shape;
}

static void native_query_order_remember(const NativeQueryLoops *loops,
                                        uint64_t shape) {
    if (shape == 0u)
        return;
    NativeQueryOrderMemo *memo =
        &native_query_order_memo[shape % NATIVE_QUERY_ORDER_MEMO];
    if (memo->shape != shape) {
        memo->shape = shape;
        memo->uses = 0u;
    }
    memo->leg_count = loops->leg_count;
    for (size_t depth = 0u; depth < loops->leg_count; depth++) {
        memo->order[depth] = (uint8_t)loops->order[depth];
        memo->decided[depth] = loops->decided[depth];
        memo->tentative[depth] = loops->tentative[depth];
    }
}

/* A depth decided by legs meeting one atom each keeps its leg while the leg
 * meets one atom; a visit where it meets more decides the depth again at
 * its next visit. */
static void native_query_order_keep(NativeQueryLoops *loops, size_t depth,
                                    uint64_t met) {
    if (loops->tentative[depth] && met > 1u) {
        loops->decided[depth] = false;
        loops->tentative[depth] = false;
        loops->samples[depth] = 0u;
    }
}

static size_t native_query_keys_hash(const AtomId *key, size_t width) {
    uint64_t hash = UINT64_C(0x9e3779b97f4a7c15);
    for (size_t k = 0u; k < width; k++)
        hash = (hash ^ (uint64_t)key[k]) * UINT64_C(0xff51afd7ed558ccd);
    return (size_t)(hash ^ (hash >> 32));
}

/* The slot of KEY in the index of KEYS: the slot holding it, *found
 * true, or the free slot it would take. */
static size_t native_query_keys_slot(const NativeQueryKeys *keys,
                                     const AtomId *key, bool *found) {
    size_t mask = keys->slot_cap - 1u;
    for (size_t slot = native_query_keys_hash(key, keys->width) & mask;;
         slot = (slot + 1u) & mask) {
        size_t at = keys->slots[slot];
        if (at == SIZE_MAX ||
            memcmp(keys->ids + at * keys->width, key,
                   keys->width * sizeof(*key)) == 0) {
            *found = at != SIZE_MAX;
            return slot;
        }
    }
}

static bool native_query_keys_contain(const NativeQueryKeys *keys,
                                      const AtomId *key) {
    if (keys->width == 0u)
        return keys->read;
    bool found = false;
    if (keys->slot_cap != 0u)
        (void)native_query_keys_slot(keys, key, &found);
    return found;
}

/* Remember KEY once; the index doubles at half load.  False when it
 * cannot grow. */
static bool native_query_keys_add(NativeQueryKeys *keys, const AtomId *key) {
    bool found = false;
    if (keys->slot_cap != 0u) {
        (void)native_query_keys_slot(keys, key, &found);
        if (found)
            return true;
    }
    if ((keys->len + 1u) * 2u > keys->slot_cap) {
        size_t cap = keys->slot_cap ? keys->slot_cap * 2u : 64u;
        size_t *slots = malloc(cap * sizeof(*slots));
        if (!slots)
            return false;
        for (size_t slot = 0u; slot < cap; slot++)
            slots[slot] = SIZE_MAX;
        free(keys->slots);
        keys->slots = slots;
        keys->slot_cap = cap;
        for (size_t at = 0u; at < keys->len; at++) {
            bool again = false;
            keys->slots[native_query_keys_slot(
                keys, keys->ids + at * keys->width, &again)] = at;
        }
    }
    if (keys->len == keys->cap) {
        size_t cap = keys->cap ? keys->cap * 2u : 64u;
        AtomId *ids = realloc(keys->ids,
                              cap * keys->width * sizeof(*keys->ids));
        if (!ids)
            return false;
        keys->ids = ids;
        keys->cap = cap;
    }
    memcpy(keys->ids + keys->len * keys->width, key,
           keys->width * sizeof(*key));
    keys->slots[native_query_keys_slot(keys, key, &found)] = keys->len++;
    return true;
}

/* A leg read afresh is read in turn under the bindings in hand: note its
 * key. */
static bool native_query_afresh_note(NativeQueryLoops *loops, size_t leg) {
    NativeQueryKeys *keys = &loops->keys[leg];
    keys->read = true;
    if (keys->width == 0u)
        return true;
    const NativeQueryLeg *read = &loops->legs[leg];
    AtomId key[NATIVE_QUERY_LEG_ARITY];
    for (size_t k = 0u; k < keys->width; k++)
        key[k] = loops->values[read->slot[keys->columns[k]]];
    return native_query_keys_add(keys, key);
}

/* Legs read afresh are read as the dialect reads them: each after the
 * legs before it, in their order, whose bindings its key records.  The
 * legs after the last of them are ordered as any.  False when such a leg
 * holds a nested column, whose instances the key does not describe. */
static bool native_query_afresh_prepare(NativeQueryLoops *loops,
                                        uint64_t afresh) {
    loops->keys = calloc(loops->leg_count, sizeof(*loops->keys));
    if (!loops->keys)
        return false;
    loops->afresh = afresh;
    size_t last = 63u - (size_t)__builtin_clzll(afresh);
    bool bound[NATIVE_QUERY_VARIABLES] = {false};
    for (size_t leg = 0u; leg < loops->leg_count; leg++) {
        loops->order[leg] = leg;
        loops->decided[leg] = leg <= last;
        loops->tentative[leg] = false;
        loops->samples[leg] = 0u;
        const NativeQueryLeg *read = &loops->legs[leg];
        if (afresh >> leg & 1u) {
            if (read->nested_any)
                return false;
            NativeQueryKeys *keys = &loops->keys[leg];
            for (CettaExprIndex c = 0u; c < read->len; c++) {
                size_t slot = read->slot[c];
                keys->first[c] = c;
                if (slot == SIZE_MAX)
                    continue;
                if (bound[slot]) {
                    keys->columns[keys->width++] = c;
                    continue;
                }
                for (CettaExprIndex d = 0u; d < c; d++) {
                    if (read->slot[d] == slot) {
                        keys->first[c] = d;
                        break;
                    }
                }
            }
        }
        for (CettaExprIndex c = 0u; c < read->len; c++) {
            size_t slot = read->slot[c];
            if (slot == NATIVE_QUERY_NESTED) {
                const NativeQueryTemplate *nested = read->nested[c];
                for (size_t n = 0u; n < nested->len; n++) {
                    if (nested->nodes[n].kind == NATIVE_QUERY_NODE_VARIABLE)
                        bound[nested->nodes[n].slot] = true;
                }
            } else if (slot != SIZE_MAX) {
                bound[slot] = true;
            }
        }
    }
    return true;
}

static void native_query_afresh_free(NativeQueryLoops *loops) {
    for (size_t leg = 0u; loops->keys && leg < loops->leg_count; leg++) {
        free(loops->keys[leg].ids);
        free(loops->keys[leg].slots);
    }
    free(loops->keys);
    loops->keys = NULL;
}

static bool native_query_loops_leg(NativeQueryLoops *loops, size_t depth) {
    if (depth == loops->leg_count) {
        if (loops->answers == UINT64_MAX)
            return false;
        loops->answers++;
        return loops->visit(loops->context, loops->values, 1u);
    }
    if (loops->read_limit && loops->read > loops->read_limit) {
        loops->declined = true;
        return false;
    }
    if ((loops->afresh >> depth & 1u) && depth > 0u &&
        !native_query_afresh_note(loops, depth))
        return false;
    if (!loops->decided[depth] && !native_query_loops_decide(loops, depth))
        return true;
    const NativeQueryLeg *leg = &loops->legs[loops->order[depth]];
    /* A leg kept in a relation that no atom can match reads its facts
     * alone. */
    SpaceDenseForm form;
    bool kept = native_query_leg_form(loops, leg, &form);
    if (kept && !native_query_kept_atoms(loops, loops->order[depth])) {
        NativeQueryFacts facts;
        native_query_facts_init(&facts, form.arity);
        bool ok = native_query_kept_select(loops, leg, form, &facts);
        native_query_order_keep(loops, depth, native_query_facts_count(&facts));
        ok = ok && native_query_kept_visit(loops, leg, &facts, depth);
        native_query_facts_free(&facts);
        return ok;
    }
    for (CettaExprIndex c = 0u; c < leg->len; c++) {
        if (leg->slot[c] == SIZE_MAX && leg->fixed[c] == CETTA_ATOM_ID_NONE)
            return true;
    }
    /* A head the space keeps in a relation: its facts, and any copies kept
     * as atoms, both taken before either is visited. */
    NativeQueryFacts facts;
    native_query_facts_init(&facts, kept ? form.arity : 1u);
    if (kept && !native_query_kept_select(loops, leg, form, &facts)) {
        native_query_facts_free(&facts);
        return false;
    }
    if (kept)
        space_dense_reading_begin();
    CettaIndex *atom_indices = NULL;
    CettaIndex atom_count = 0u;
    bool probed = native_query_leg_atoms(loops, leg, &atom_indices, &atom_count);
    if (kept)
        space_dense_reading_end();
    native_query_order_keep(loops, depth,
                            (uint64_t)atom_count +
                                (kept ? native_query_facts_count(&facts) : 0u));
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_NATIVE_QUERY_LOOP_OCCURRENCE,
                            atom_count);
    if (!probed) {
        native_query_facts_free(&facts);
        free(atom_indices);
        return false;
    }
    bool ok = !kept || native_query_kept_visit(loops, leg, &facts, depth);
    native_query_facts_free(&facts);
    size_t fresh[NATIVE_QUERY_VARIABLES];
    for (CettaIndex r = 0u; ok && r < atom_count; r++) {
        AtomId id =
            space_match_candidate_atom_id_at64(leg->space, atom_indices[r]);
        if (!tu_hdr(loops->universe, id) ||
            tu_kind(loops->universe, id) == ATOM_VAR) {
            loops->declined = true;
            ok = false;
            break;
        }
        /* A carrier atom (cons cells, a list pattern) spells a shape other
         * than its encoding: its length and its first element are not the
         * list's.  It is not read by ids. */
        if (tu_is_carrier(loops->universe, id)) {
            loops->declined = true;
            ok = false;
            break;
        }
        if (tu_kind(loops->universe, id) != ATOM_EXPR ||
            tu_arity(loops->universe, id) != leg->len)
            continue;
        /* An atom an atom the pattern fixes refutes cannot match, whatever
         * variables it holds; an atom holding one that could unify with the
         * pattern is not read by ids. */
        bool refuted = false;
        for (CettaExprIndex c = 0u; !refuted && c < leg->len; c++) {
            AtomId child = tu_child(loops->universe, id, c);
            refuted = leg->slot[c] == SIZE_MAX && child != leg->fixed[c] &&
                !tu_has_vars(loops->universe, child);
        }
        if (refuted)
            continue;
        if (tu_has_vars(loops->universe, id)) {
            /* A nested column meets an atom holding variables both ways. */
            if (leg->nested_any) {
                loops->declined = true;
                ok = false;
                break;
            }
            ok = native_query_open_atom(loops, leg, id, depth);
            continue;
        }
        size_t fresh_len = 0u;
        bool matched = true;
        for (CettaExprIndex c = 0u; matched && c < leg->len; c++) {
            AtomId child = tu_child(loops->universe, id, c);
            size_t slot = leg->slot[c];
            if (slot == SIZE_MAX) {
                matched = child == leg->fixed[c];
            } else if (slot == NATIVE_QUERY_NESTED) {
                size_t node = 0u;
                matched = native_query_nested_match(loops, leg->nested[c], &node,
                                                    child, fresh, &fresh_len);
                ok = !loops->declined;
            } else if (loops->bound[slot]) {
                matched = child == loops->values[slot];
            } else if (!native_query_exact_value(loops, child)) {
                loops->declined = true;
                ok = false;
                matched = false;
            } else {
                loops->values[slot] = child;
                loops->bound[slot] = true;
                fresh[fresh_len++] = slot;
            }
        }
        if (matched)
            ok = native_query_loops_leg(loops, depth + 1u);
        for (size_t i = 0u; i < fresh_len; i++)
            loops->bound[fresh[i]] = false;
    }
    free(atom_indices);
    return ok;
}

/* The atoms given as a list: each element the one leg fits binds its
 * variables, and the loop past the last leg answers. */
static bool native_query_atoms_leg(NativeQueryLoops *loops, Atom *atoms) {
    const NativeQueryLeg *leg = &loops->legs[0];
    size_t fresh[NATIVE_QUERY_LEG_ARITY];
    for (CettaExprIndex r = 0u; r < atoms->expr.len; r++) {
        Atom *atom = atoms->expr.elems[r];
        if (loops->whole_atoms) {
            loops->values[0] = term_universe_store_atom_id(
                loops->universe, loops->arena, atom);
            if (loops->values[0] == CETTA_ATOM_ID_NONE) {
                loops->declined = true;
                return false;
            }
            loops->bound[0] = true;
            bool ok = native_query_loops_leg(loops, 1u);
            loops->bound[0] = false;
            if (!ok)
                return false;
            continue;
        }
        if (atom->kind != ATOM_EXPR || atom->expr.len != leg->len)
            continue;
        size_t fresh_len = 0u;
        bool matched = true;
        for (CettaExprIndex c = 0u; matched && c < leg->len; c++) {
            AtomId child = term_universe_store_atom_id(
                loops->universe, loops->arena, atom->expr.elems[c]);
            size_t slot = leg->slot[c];
            if (child == CETTA_ATOM_ID_NONE) {
                loops->declined = true;
                return false;
            } else if (slot == SIZE_MAX) {
                matched = child == leg->fixed[c];
            } else if (loops->bound[slot]) {
                matched = child == loops->values[slot];
            } else {
                loops->values[slot] = child;
                loops->bound[slot] = true;
                fresh[fresh_len++] = slot;
            }
        }
        bool ok = !matched || native_query_loops_leg(loops, 1u);
        for (size_t i = 0u; i < fresh_len; i++)
            loops->bound[fresh[i]] = false;
        if (!ok)
            return false;
    }
    return true;
}

/* Whether every element of a list of atoms is an atom equal only to itself,
 * so meeting a pattern compares ids. */
static bool native_query_atoms_exact(Atom *atoms) {
    if (!atoms || atoms->kind != ATOM_EXPR || atom_has_vars(atoms))
        return false;
    for (CettaExprIndex r = 0u; r < atoms->expr.len; r++) {
        if (!atom_equals_only_itself(atoms->expr.elems[r]))
            return false;
    }
    return true;
}

static AtomId native_query_instance_id(const NativeQueryTemplate *template,
                                       size_t *position,
                                       TermUniverse *universe,
                                       const AtomId *values) {
    const NativeQueryNode *node = &template->nodes[(*position)++];
    switch (node->kind) {
    case NATIVE_QUERY_NODE_CONSTANT:
        return node->id;
    case NATIVE_QUERY_NODE_VARIABLE:
        return values[node->slot];
    case NATIVE_QUERY_NODE_EXPRESSION:
        break;
    }
    AtomId children[NATIVE_QUERY_TEMPLATE_NODES];
    for (CettaExprIndex i = 0u; i < node->arity; i++) {
        children[i] = native_query_instance_id(template, position, universe,
                                               values);
        if (children[i] == CETTA_ATOM_ID_NONE)
            return CETTA_ATOM_ID_NONE;
    }
    return tu_expr_from_ids(universe, children, node->arity);
}

/* The integer a node's value is; false for any other value. */
static bool native_query_node_int(const NativeQueryNode *node,
                                  const TermUniverse *universe,
                                  const AtomId *values, int64_t *out) {
    AtomId id = node->kind == NATIVE_QUERY_NODE_CONSTANT ? node->id
        : node->kind == NATIVE_QUERY_NODE_VARIABLE ? values[node->slot]
        : CETTA_ATOM_ID_NONE;
    if (id == CETTA_ATOM_ID_NONE || tu_kind(universe, id) != ATOM_GROUNDED ||
        tu_ground_kind(universe, id) != GV_INT)
        return false;
    *out = tu_int(universe, id);
    return true;
}

/* The integer an operand of an integer comparison is under a solution
 * (CettaNativeIntOperand); false where the run must decline. */
static bool native_query_operand_int(const NativeQueryTemplate *operand,
                                     CettaNativeIntOperand as,
                                     const TermUniverse *universe,
                                     const AtomId *values, int64_t *out) {
    const NativeQueryNode *nodes = operand->nodes;
    if (as == CETTA_NATIVE_INT_VALUE)
        return operand->len == 1u &&
            native_query_node_int(&nodes[0], universe, values, out);
    /* (HEAD A B): the expression's node, its head, and its two operands. */
    int64_t a = 0, b = 0;
    if (operand->len != 4u || nodes[0].kind != NATIVE_QUERY_NODE_EXPRESSION ||
        nodes[0].arity != 3u ||
        !native_query_node_int(&nodes[2], universe, values, &a) ||
        !native_query_node_int(&nodes[3], universe, values, &b))
        return false;
    switch (as) {
    case CETTA_NATIVE_INT_SUM:
        return !__builtin_add_overflow(a, b, out);
    case CETTA_NATIVE_INT_DIFFERENCE:
        return !__builtin_sub_overflow(a, b, out);
    case CETTA_NATIVE_INT_PRODUCT:
        return !__builtin_mul_overflow(a, b, out);
    case CETTA_NATIVE_INT_QUOTIENT:
    case CETTA_NATIVE_INT_REMAINDER:
        if (a < 0 || b <= 0)
            return false;
        *out = as == CETTA_NATIVE_INT_QUOTIENT ? a / b : a % b;
        return true;
    case CETTA_NATIVE_INT_VALUE:
        break;
    }
    return false;
}

/* The id of the instance of `template` under `values` when the universe
 * holds it, CETTA_ATOM_ID_NONE when it does not: nothing is stored. */
static AtomId native_query_lookup_id(const NativeQueryTemplate *template,
                                     size_t *position,
                                     const TermUniverse *universe,
                                     const AtomId *values) {
    const NativeQueryNode *node = &template->nodes[(*position)++];
    switch (node->kind) {
    case NATIVE_QUERY_NODE_CONSTANT:
        return node->id;
    case NATIVE_QUERY_NODE_VARIABLE:
        return values[node->slot];
    case NATIVE_QUERY_NODE_EXPRESSION:
        break;
    }
    AtomId children[NATIVE_QUERY_TEMPLATE_NODES];
    bool absent = false;
    for (CettaExprIndex i = 0u; i < node->arity; i++) {
        children[i] = native_query_lookup_id(template, position, universe,
                                             values);
        absent |= children[i] == CETTA_ATOM_ID_NONE;
    }
    return absent ? CETTA_ATOM_ID_NONE
                  : tu_expr_lookup_ids(universe, children, node->arity);
}

static Atom *native_query_instance_atom(const NativeQueryTemplate *template,
                                        size_t *position,
                                        TermUniverse *universe, Arena *arena,
                                        const AtomId *values) {
    const NativeQueryNode *node = &template->nodes[(*position)++];
    switch (node->kind) {
    case NATIVE_QUERY_NODE_CONSTANT:
        return node->atom;
    case NATIVE_QUERY_NODE_VARIABLE:
        return term_universe_get_atom(universe, values[node->slot]);
    case NATIVE_QUERY_NODE_EXPRESSION:
        break;
    }
    Atom **elements = node->arity
        ? arena_alloc(arena, sizeof(*elements) * node->arity) : NULL;
    if (node->arity && !elements)
        return NULL;
    for (CettaExprIndex i = 0u; i < node->arity; i++) {
        elements[i] = native_query_instance_atom(template, position, universe,
                                                 arena, values);
        if (!elements[i])
            return NULL;
    }
    return atom_expr(arena, elements, node->arity);
}

typedef struct {
    AtomId *ids;
    size_t len;
    size_t cap;
} NativeQueryIds;

static bool native_query_ids_push(NativeQueryIds *ids, AtomId id) {
    if (ids->len == ids->cap) {
        size_t cap = ids->cap ? ids->cap * 2u : 256u;
        if (cap > SIZE_MAX / sizeof(*ids->ids))
            return false;
        AtomId *grown = realloc(ids->ids, cap * sizeof(*grown));
        if (!grown)
            return false;
        ids->ids = grown;
        ids->cap = cap;
    }
    ids->ids[ids->len++] = id;
    return true;
}

typedef struct {
    const CettaNativeQuery *query;
    const NativeQueryTemplate *answer;
    const NativeQueryTemplate *effects;
    /* A guarded query's guard, and the answer of the branch an atom meeting
     * the guard takes (CettaNativeQuery.guard_space); NULL otherwise. */
    const NativeQueryTemplate *guard;
    const NativeQueryTemplate *else_answer;
    TermUniverse *universe;
    Arena *arena;
    /* Additions alone are handed to the dialect in chunks as they come;
     * otherwise each effect's instances wait for the end of the
     * enumeration, in `deferred`. */
    bool deferred;
    NativeQueryIds *pending;
    NativeQueryIds *waiting;
    /* The additions made by pairs, whose instances wait as the two ids of
     * their columns. */
    bool *by_tuples;
    /* Answers that are not one ground atom. */
    Atom **items;
    size_t item_len;
    size_t item_cap;
    /* Whether any effect has been handed to the dialect. */
    bool made;
    bool protocol_mismatch;
    uint64_t read_multiplicity;
    /* The slots of the template's variable heads, whose values each
     * solution asks the host about (CettaNativeQuery.inert_heads), and the
     * values last answered, by their ids' low bits. */
    size_t inert_slots[4];
    size_t inert_slot_count;
    AtomId inert_seen[16];
    bool inert_ok[16];
    /* A distinct query's key (CettaNativeQuery.distinct_key), and the ids
     * of the instances it has met, open-addressed. */
    const NativeQueryTemplate *distinct;
    AtomId *met;
    size_t met_len, met_cap;
    /* The loops, when they enumerate: legs read afresh keep their keys
     * there. */
    NativeQueryLoops *loops;
    /* Under an insert, the guard instances the solutions have made, keyed
     * by the values of the guard's variables (GUARD_SLOTS, INSERTED.width
     * of them; a ground guard's one instance by INSERTED.read). */
    bool inserting;
    NativeQueryKeys inserted;
    size_t guard_slots[NATIVE_QUERY_LEG_ARITY];
    /* Solutions the enumeration counted whose branch answers nothing
     * (CettaNativeQuery.else_empty). */
    uint64_t unanswered;
    /* A filtered query's operands, each filter's left and right in turn
     * (CettaNativeQuery.filters). */
    const NativeQueryTemplate *filters;
    size_t filter_count;
} NativeQueryRun;

/* Whether the instance `id` of a distinct query's key is new: recorded,
 * *fresh is true; met before, false.  False when the set cannot grow. */
static bool native_query_distinct_fresh(NativeQueryRun *run, AtomId id,
                                        bool *fresh) {
    if ((run->met_len + 1u) * 2u > run->met_cap) {
        size_t cap = run->met_cap ? run->met_cap * 2u : 256u;
        AtomId *grown = malloc(sizeof(*grown) * cap);
        if (!grown)
            return false;
        for (size_t i = 0u; i < cap; i++)
            grown[i] = CETTA_ATOM_ID_NONE;
        for (size_t i = 0u; i < run->met_cap; i++) {
            AtomId old = run->met[i];
            if (old == CETTA_ATOM_ID_NONE)
                continue;
            size_t slot = (size_t)((old * UINT64_C(0x9e3779b97f4a7c15)) >> 32) &
                (cap - 1u);
            while (grown[slot] != CETTA_ATOM_ID_NONE)
                slot = (slot + 1u) & (cap - 1u);
            grown[slot] = old;
        }
        free(run->met);
        run->met = grown;
        run->met_cap = cap;
    }
    size_t slot = (size_t)((id * UINT64_C(0x9e3779b97f4a7c15)) >> 32) &
        (run->met_cap - 1u);
    while (run->met[slot] != CETTA_ATOM_ID_NONE) {
        if (run->met[slot] == id) {
            *fresh = false;
            return true;
        }
        slot = (slot + 1u) & (run->met_cap - 1u);
    }
    run->met[slot] = id;
    run->met_len++;
    *fresh = true;
    return true;
}

/* Whether every variable head of the template has a value that cannot be
 * applied in this solution. */
static bool native_query_heads_inert(NativeQueryRun *run,
                                     const AtomId *values) {
    for (size_t i = 0u; i < run->inert_slot_count; i++) {
        AtomId value = values[run->inert_slots[i]];
        size_t seen = (size_t)(value & 15u);
        if (run->inert_seen[seen] != value) {
            run->inert_seen[seen] = value;
            run->inert_ok[seen] = run->query->head_inert(
                run->query->head_space, run->universe, value);
        }
        if (!run->inert_ok[seen])
            return false;
    }
    return true;
}

/* The columns of each instance of an addition by tuples. */
static inline uint32_t native_query_effect_arity(const NativeQueryRun *run,
                                                 size_t effect) {
    return run->effects[effect].nodes[0].arity - 1u;
}

/* Hand COUNT tuples of an addition by tuples to the dialect. */
static bool native_query_hand_tuples(NativeQueryRun *run, size_t effect,
                                     const AtomId *tuples, size_t count) {
    const CettaNativeQuery *query = run->query;
    const NativeQueryNode *head = &run->effects[effect].nodes[1];
    run->made = true;
    return query->apply_tuples(query->apply_context, &query->effects[effect],
                               head->atom, head->id,
                               native_query_effect_arity(run, effect),
                               tuples, count);
}

/* Make effect EFFECT for COUNT instances.  An insert's instances are
 * distinct and absent from its target: the solution making each read the
 * guard first, the instances earlier solutions made included
 * (native_query_visit). */
static bool native_query_apply_ids(NativeQueryRun *run, size_t effect,
                                   const AtomId *ids, size_t count) {
    const CettaNativeQuery *query = run->query;
    run->made = true;
    return query->apply(query->apply_context, &query->effects[effect], ids,
                        count);
}

static bool native_query_flush(NativeQueryRun *run, size_t effect) {
    if (run->by_tuples[effect]) {
        NativeQueryIds *tuples = &run->pending[effect];
        uint32_t arity = native_query_effect_arity(run, effect);
        bool made = tuples->len == 0u ||
            native_query_hand_tuples(run, effect, tuples->ids,
                                     tuples->len / arity);
        tuples->len = 0u;
        return made;
    }
    NativeQueryIds *ids = &run->pending[effect];
    if (ids->len == 0u)
        return true;
    bool made = native_query_apply_ids(run, effect, ids->ids, ids->len);
    ids->len = 0u;
    return made;
}

static bool native_query_act(NativeQueryRun *run, uint32_t effect, AtomId id) {
    if (run->deferred)
        return native_query_ids_push(&run->waiting[effect], id);
    if (run->pending[effect].len == NATIVE_QUERY_CHUNK &&
        !native_query_flush(run, effect))
        return false;
    return native_query_ids_push(&run->pending[effect], id);
}

/* A guarded query's answers differ by branch, so a ground answer is kept
 * as an item there, as any other is. */
static bool native_query_answer_of(NativeQueryRun *run,
                                   const NativeQueryTemplate *answer,
                                   const AtomId *values, uint64_t weight) {
    if (run->query->count_only || (answer->ground && !run->guard))
        return true;
    size_t position = 0u;
    Atom *instance = native_query_instance_atom(
        answer, &position, run->universe, run->arena, values);
    if (!instance || weight > SIZE_MAX - run->item_len)
        return false;
    size_t need = run->item_len + (size_t)weight;
    if (need > run->item_cap) {
        size_t cap = run->item_cap ? run->item_cap : 64u;
        while (cap < need) {
            if (cap > SIZE_MAX / 2u / sizeof(*run->items))
                return false;
            cap *= 2u;
        }
        Atom **items = realloc(run->items, cap * sizeof(*items));
        if (!items)
            return false;
        run->items = items;
        run->item_cap = cap;
    }
    for (uint64_t copy = 0u; copy < weight; copy++)
        run->items[run->item_len++] = instance;
    return true;
}

static bool native_query_answer(NativeQueryRun *run, const AtomId *values,
                                uint64_t weight) {
    return native_query_answer_of(run, run->answer, values, weight);
}

/* The other branch of a guarded query for WEIGHT solutions: its answer,
 * or none (CettaNativeQuery.else_empty). */
static bool native_query_else(NativeQueryRun *run, const AtomId *values,
                              uint64_t weight) {
    if (!run->else_answer) {
        run->unanswered += weight;
        return true;
    }
    return native_query_answer_of(run, run->else_answer, values, weight);
}

/* Whether a solution meets a guard instance an earlier solution inserted,
 * noting its instance when it does not.  False when the note cannot be
 * made. */
static bool native_query_inserted_before(NativeQueryRun *run,
                                         const AtomId *values, bool *held) {
    NativeQueryKeys *keys = &run->inserted;
    if (keys->width == 0u) {
        *held = keys->read;
        keys->read = true;
        return true;
    }
    AtomId key[NATIVE_QUERY_LEG_ARITY];
    for (size_t k = 0u; k < keys->width; k++)
        key[k] = values[run->guard_slots[k]];
    *held = native_query_keys_contain(keys, key);
    return *held || native_query_keys_add(keys, key);
}

/* Whether an addition makes its instances by tuples: its data is
 * (h X1 ... Xk), h a symbol and each Xi an atom or a variable, into a set
 * that may keep h in a relation.  The space takes each tuple into the
 * relation once h has one, and as an atom before (space_add_dense_tuples).
 * An insert is one too: the run knows the instances it made by the
 * guard's values (native_query_inserted_before), not by records. */
static bool native_query_adds_tuples(const CettaNativeQuery *query,
                                     const CettaNativeQueryEffect *effect,
                                     const NativeQueryTemplate *data) {
    const NativeQueryNode *nodes = data->nodes;
    if (!query->apply_tuples || effect->removal ||
        !space_is_set(effect->target) || data->len < 3u ||
        data->len > CETTA_TUPLE_MAX_ARITY + 2u ||
        nodes[0].kind != NATIVE_QUERY_NODE_EXPRESSION ||
        nodes[0].arity + 1u != data->len ||
        nodes[1].kind != NATIVE_QUERY_NODE_CONSTANT || !nodes[1].atom ||
        nodes[1].atom->kind != ATOM_SYMBOL)
        return false;
    for (size_t c = 2u; c < data->len; c++)
        if (nodes[c].kind == NATIVE_QUERY_NODE_EXPRESSION)
            return false;
    return space_dense_may_hold(
        effect->target, atom_symbol_current_id(nodes[1].atom));
}

/* Whether the guard's instance, a flat fact (h c1 ... ck), is one a flat
 * relation of the guard's space keeps for h, and then in *HELD whether the
 * relation holds it, asked by its columns.  False where the guard is no
 * flat fact or h keeps no flat relation of k columns. */
static bool native_query_guard_columns(const NativeQueryRun *run,
                                       const AtomId *values, bool *held) {
    const NativeQueryTemplate *guard = run->guard;
    const NativeQueryNode *nodes = guard->nodes;
    if (guard->len < 3u || guard->len > CETTA_TUPLE_MAX_ARITY + 2u ||
        nodes[0].kind != NATIVE_QUERY_NODE_EXPRESSION ||
        nodes[0].arity + 1u != guard->len ||
        nodes[1].kind != NATIVE_QUERY_NODE_CONSTANT || !nodes[1].atom ||
        nodes[1].atom->kind != ATOM_SYMBOL)
        return false;
    uint32_t arity = (uint32_t)(guard->len - 2u);
    AtomId columns[CETTA_TUPLE_MAX_ARITY];
    for (uint32_t c = 0u; c < arity; c++) {
        const NativeQueryNode *column = &nodes[c + 2u];
        if (column->kind == NATIVE_QUERY_NODE_EXPRESSION)
            return false;
        columns[c] = column->kind == NATIVE_QUERY_NODE_CONSTANT
            ? column->id : values[column->slot];
        if (columns[c] == CETTA_ATOM_ID_NONE)
            return false;
    }
    return space_dense_holds_columns(run->query->guard_space,
                                     atom_symbol_current_id(nodes[1].atom), columns, arity,
                                     held);
}

static bool native_query_visit(void *context, const AtomId *values,
                               uint64_t weight) {
    NativeQueryRun *run = context;
    const CettaNativeQuery *query = run->query;
    /* A head that can be applied declines the run, which has made no
     * effect. */
    if (run->inert_slot_count && !native_query_heads_inert(run, values))
        return false;
    /* A distinct query answers each instance of its key once, with the
     * first solution that makes it; an instance holding a variable
     * declines the run, which has made no effect. */
    if (run->distinct) {
        size_t position = 0u;
        AtomId key = native_query_instance_id(run->distinct, &position,
                                              run->universe, values);
        bool fresh = false;
        if (key == CETTA_ATOM_ID_NONE || tu_has_vars(run->universe, key) ||
            !native_query_distinct_fresh(run, key, &fresh))
            return false;
        if (!fresh)
            return true;
        weight = 1u;
    }
    /* A filtered solution compares each filter's operands, by id or as
     * integers: one a filter refuses answers the other branch. */
    for (size_t filter = 0u; filter < run->filter_count; filter++) {
        CettaNativeFilterOp op = query->filters[filter].op;
        bool met;
        if (op == CETTA_NATIVE_FILTER_ALIKE ||
            op == CETTA_NATIVE_FILTER_APART) {
            size_t position = 0u;
            AtomId left = native_query_instance_id(
                &run->filters[2u * filter], &position, run->universe, values);
            position = 0u;
            AtomId right = native_query_instance_id(
                &run->filters[2u * filter + 1u], &position, run->universe,
                values);
            if (left == CETTA_ATOM_ID_NONE || right == CETTA_ATOM_ID_NONE)
                return false;
            /* Ids tell apart only values each equal to itself alone: a
             * value of another kind declines the run, which has made no
             * effect. */
            if (left != right &&
                (!term_universe_equals_only_itself(run->universe, left, UINT32_MAX) ||
                 !term_universe_equals_only_itself(run->universe, right, UINT32_MAX)))
                return false;
            met = (left == right) == (op == CETTA_NATIVE_FILTER_ALIKE);
        } else {
            /* Integers compare by value; any other value declines the run,
             * and the ordinary path compares it, or raises. */
            int64_t left = 0, right = 0;
            if (!native_query_operand_int(&run->filters[2u * filter],
                                          query->filters[filter].left_as,
                                          run->universe, values, &left) ||
                !native_query_operand_int(&run->filters[2u * filter + 1u],
                                          query->filters[filter].right_as,
                                          run->universe, values, &right))
                return false;
            met = op == CETTA_NATIVE_FILTER_LESS ? left < right
                : op == CETTA_NATIVE_FILTER_NOT_LESS ? !(left < right)
                : op == CETTA_NATIVE_FILTER_INT_ALIKE ? left == right
                : left != right;
        }
        if (!met)
            return native_query_else(run, values, weight);
    }
    /* A guarded solution reads its guard: an atom or a fact that is the
     * guard's instance takes the other branch, which makes no effect.  A
     * relation holds its facts with no record of each.  An instance the
     * universe has no record of is held by no atom, each atom having one: a
     * flat relation answers it by its columns, and for a relation of deep
     * facts the record is made and asked for all the same. */
    if (run->guard) {
        size_t position = 0u;
        AtomId probe = native_query_lookup_id(run->guard, &position,
                                              run->universe, values);
        bool held = false;
        bool by_columns = probe == CETTA_ATOM_ID_NONE &&
            space_dense_facts(query->guard_space) != 0u &&
            native_query_guard_columns(run, values, &held);
        if (probe == CETTA_ATOM_ID_NONE && !by_columns &&
            space_dense_facts(query->guard_space) != 0u) {
            position = 0u;
            probe = native_query_instance_id(run->guard, &position,
                                             run->universe, values);
            if (probe == CETTA_ATOM_ID_NONE)
                return false;
        }
        if (!by_columns)
            held = probe != CETTA_ATOM_ID_NONE &&
                space_holds_atom_id_exact(query->guard_space, probe);
        /* Under an insert, a solution meeting an instance an earlier one
         * made reads it held. */
        if (!held && run->inserting &&
            !native_query_inserted_before(run, values, &held))
            return false;
        if (held)
            return native_query_else(run, values, weight);
    }
    for (size_t effect = 0u; effect < query->effect_count; effect++) {
        const CettaNativeQueryEffect *made = &query->effects[effect];
        if (run->by_tuples[effect]) {
            /* A set holds the instance once, however many answers give it. */
            const NativeQueryNode *nodes = run->effects[effect].nodes;
            uint32_t arity = native_query_effect_arity(run, effect);
            NativeQueryIds *tuples = run->deferred ? &run->waiting[effect]
                                                   : &run->pending[effect];
            if (!run->deferred &&
                tuples->len == (size_t)arity * NATIVE_QUERY_CHUNK &&
                !native_query_flush(run, effect))
                return false;
            for (uint32_t c = 0u; c < arity; c++) {
                const NativeQueryNode *column = &nodes[c + 2u];
                AtomId id = column->kind == NATIVE_QUERY_NODE_CONSTANT
                    ? column->id : values[column->slot];
                if (id == CETTA_ATOM_ID_NONE ||
                    !native_query_ids_push(tuples, id))
                    return false;
            }
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_NATIVE_QUERY_EFFECT_INSTANCE);
            continue;
        }
        size_t position = 0u;
        AtomId id = native_query_instance_id(&run->effects[effect], &position,
                                             run->universe, values);
        if (id == CETTA_ATOM_ID_NONE)
            return false;
        if (made->refuse_theory_heads) {
            /* Every change waits for the end, so declining here makes
             * none. */
            const CettaTermHdr *hdr = tu_hdr(run->universe, id);
            if (!hdr || (hdr->tag == ATOM_EXPR &&
                         space_theory_is_theory_head(hdr->sym_or_head)))
                return false;
        }
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_NATIVE_QUERY_EFFECT_INSTANCE);
        /* Set insertion is idempotent. Bag additions and one-occurrence
         * removals happen once for every witness, including its weight. */
        uint64_t copies =
            made->insert || (!made->removal && space_is_set(made->target))
            ? 1u : weight;
        for (uint64_t copy = 0u; copy < copies; copy++) {
            if (!native_query_act(run, (uint32_t)effect, id))
                return false;
        }
    }
    return native_query_answer(run, values, weight);
}

static bool native_query_read_refuses(const Atom *atom, void *unused) {
    (void)unused;
    if (atom->kind == ATOM_GROUNDED)
        return atom->ground.gkind != GV_INT && atom->ground.gkind != GV_BOOL &&
            atom->ground.gkind != GV_STRING;
    if (atom->kind != ATOM_EXPR) return false;
    if (atom_is_carrier(atom) || atom_petta_value_representation(atom) != PETTA_VALUE_ORDINARY)
        return true;
    return atom->expr.len && atom->expr.elems[0]->kind == ATOM_SYMBOL &&
        (atom_is_symbol(atom->expr.elems[0], "cons") || atom_is_symbol(atom->expr.elems[0], "cons-atom"));
}

static bool native_query_read_data(Atom *atom) {
    /* Small ordinary templates need no graph table. If this local walk
     * fills, the checked graph walker handles sharing, cycles and depth. */
    Atom *pending[16] = {atom};
    size_t next = 0u, end = 1u;
    bool overflow = false;
    while (next < end) {
        Atom *part = pending[next++];
        if (native_query_read_refuses(part, NULL)) return false;
        if (part->kind == ATOM_EXPR) {
            if (part->expr.len > 16u - end) {
                overflow = true;
                break;
            }
            for (CettaExprIndex i = 0u; i < part->expr.len; i++)
                pending[end++] = part->expr.elems[i];
        }
    }
    if (!overflow && next == end) return true;
    bool complete = false;
    bool refused = atom_graph_any_checked(atom, native_query_read_refuses, NULL, NULL,
                                           SIZE_MAX, &complete);
    return complete && !refused;
}

/* LibTransform.transform_reads_eq_match preserves the full list of matches,
 * including duplicates. The actual join supplies an already-unified frame;
 * this rule has no additional tells, checks, takes or variable publication. */
static bool native_query_read_admitted(const CettaNativeQuery *query) {
    if (!query->read_protocol || query->consumer != CETTA_NATIVE_QUERY_COLLECT ||
        query->effect_count || query->guard_space || query->filter_count || query->distinct_key ||
        query->inert_head_count || query->afresh || query->atoms ||
        !native_query_read_data(query->template_atom))
        return false;
    /* The join, including its open-row interpreter, supplies the
     * actual matching frame. Unrelated open rows have no bearing on
     * whether this template is a pure projection of that frame. */
    for (size_t i = 0u; i < query->pattern_count; i++) {
        const Space *source = query->sources ? query->sources[i] : query->source;
        if (!source || source->overlay_base || source->imported_len || source->dep_count ||
            source->match_backend.kind != SPACE_ENGINE_NATIVE ||
            !native_query_read_data(query->patterns[i])) return false;
    }
    return true;
}

typedef struct {
    NativeQueryRun *run;
    const AtomId *values;
    uint64_t multiplicity;
} Explorer;

static bool tc_fire_mark(Explorer *x) { (void)x; return true; }
static void tc_fire_undo(Explorer *x) { (void)x; }
static bool tc_fire_after_tells(Explorer *x) { (void)x; return true; }
static bool tc_fire_tells(Explorer *x) { (void)x; return true; }
static bool tc_fire_checks(Explorer *x) { (void)x; return true; }
static bool tc_fire_checks_first(Explorer *x) { return tc_fire_checks(x); }
static bool tc_fire_loose(Explorer *x) { (void)x; return false; }
static bool tc_fire_admit_loose(Explorer *x) { (void)x; return false; }
static bool tc_fire_admit(Explorer *x) {
    /* Multiplicity is the number of ordered occurrence tuples represented
     * by this solution. Each emits one complete instance; none is deduped. */
    if (x->multiplicity > UINT64_MAX - x->run->read_multiplicity ||
        !native_query_answer(x->run, x->values, x->multiplicity)) return false;
    x->run->read_multiplicity += x->multiplicity;
    return true;
}

#include "../native/tcalc/tcalc_fire.generated.h"

static bool native_query_read_visit(void *context, const AtomId *values, uint64_t weight) {
    Explorer frame = {context, values, weight};
    return tc_fire(&frame) == tc_fire_answered;
}

static bool native_query_read_checked(void *context, const AtomId *values, uint64_t weight) {
    NativeQueryRun *run = context;
    size_t before = run->item_len;
    bool actual = native_query_read_visit(context, values, weight);
    Arena scratch;
    arena_init_detached(&scratch);
    NativeQueryRun reference = *run;
    reference.arena = &scratch;
    reference.items = NULL;
    reference.item_len = reference.item_cap = 0u;
    bool expected = native_query_visit(&reference, values, weight);
    bool same = actual == expected && run->item_len - before == reference.item_len;
    for (size_t i = 0u; same && i < reference.item_len; i++)
        same = atom_eq(run->items[before + i], reference.items[i]);
    free(reference.items);
    arena_free(&scratch);
    if (same) {
        cetta_check_agree(CETTA_CHECK_TRANSFORM_TCALC, CETTA_CHECK_POINT_TRANSFORM_TCALC_QUERY_READ);
    } else {
        cetta_check_disagree(CETTA_CHECK_TRANSFORM_TCALC, CETTA_CHECK_POINT_TRANSFORM_TCALC_QUERY_READ);
        run->protocol_mismatch = true;
    }
    return same && actual;
}

/* Whether no instance one effect adds is an instance another removes from
 * the same space: then making every removal first and every addition after
 * is one of the orders the solutions may take. */
static bool native_query_disjoint(const NativeQueryRun *run) {
    const CettaNativeQuery *query = run->query;
    for (size_t removal = 0u; removal < query->effect_count; removal++) {
        if (!query->effects[removal].removal)
            continue;
        const NativeQueryIds *removed_ids = &run->waiting[removal];
        size_t capacity = 16u;
        while (capacity < removed_ids->len * 2u)
            capacity <<= 1u;
        AtomId *removed = malloc(sizeof(*removed) * capacity);
        if (!removed)
            return false;
        for (size_t i = 0u; i < capacity; i++)
            removed[i] = CETTA_ATOM_ID_NONE;
        for (size_t i = 0u; i < removed_ids->len; i++) {
            AtomId id = removed_ids->ids[i];
            size_t slot = (size_t)((id * UINT64_C(0x9e3779b97f4a7c15)) >> 32) &
                (capacity - 1u);
            while (removed[slot] != CETTA_ATOM_ID_NONE && removed[slot] != id)
                slot = (slot + 1u) & (capacity - 1u);
            removed[slot] = id;
        }
        bool disjoint = true;
        for (size_t addition = 0u; disjoint && addition < query->effect_count;
             addition++) {
            const CettaNativeQueryEffect *made = &query->effects[addition];
            if (made->removal || made->target != query->effects[removal].target)
                continue;
            const NativeQueryIds *added = &run->waiting[addition];
            for (size_t i = 0u; disjoint && i < added->len; i++) {
                AtomId id = added->ids[i];
                size_t slot =
                    (size_t)((id * UINT64_C(0x9e3779b97f4a7c15)) >> 32) &
                    (capacity - 1u);
                while (removed[slot] != CETTA_ATOM_ID_NONE &&
                       removed[slot] != id)
                    slot = (slot + 1u) & (capacity - 1u);
                disjoint = removed[slot] != id;
            }
        }
        free(removed);
        if (!disjoint)
            return false;
    }
    return true;
}

/* Whether a pattern reads a head the source space keeps in a relation: the
 * loops and the dense query read relations; the relational plan reads atoms,
 * and would give the relations back to them. */
static bool native_query_meets_kept(const CettaNativeQuery *query) {
    return space_dense_meets_patterns(query->source, query->patterns,
                                      query->pattern_count);
}

static bool native_query_closed_node(const Atom *atom, void *context) {
    (void)context;
    return !atom_has_vars(atom);
}

static bool native_query_variable_node(const Atom *atom, void *context) {
    return atom->kind == ATOM_VAR &&
        var_id_eq(atom->var_id, *(const VarId *)context);
}

typedef struct {
    const CettaNativeQuery *query;
    bool complete;
} NativeQueryProjectionRead;

/* Read-only support inspection has no path-dependent binding context. The
 * shared graph visitor therefore asks each subexpression once, including
 * effect templates the bounded compiler will subsequently decline. */
static bool native_query_unread_variable(const Atom *atom, void *context) {
    if (atom->kind != ATOM_VAR)
        return false;
    NativeQueryProjectionRead *read = context;
    const CettaNativeQuery *query = read->query;
    VarId variable = atom->var_id;
    for (size_t e = 0u; e < query->effect_count; e++) {
        bool complete;
        bool found = atom_graph_any_checked(query->effects[e].data,
            native_query_variable_node, native_query_closed_node, &variable,
            NATIVE_QUERY_TEMPLATE_NODES, &complete);
        if (!complete) {
            read->complete = false;
            return true;
        }
        if (found)
            return false;
    }
    return true;
}

/* Whether the effects sum a variable out: every effect adds into a set,
 * the answers read no variable, and some variable of the patterns is read
 * by no effect.  Only then does the dense query make each instance once for
 * many solutions; over relations kept as bits it copies their pairs, which
 * the loops read in place. */
static bool native_query_projects(const CettaNativeQuery *query) {
    if (query->effect_count == 0u ||
        (!query->count_only && query->template_atom &&
         atom_has_vars(query->template_atom)))
        return false;
    for (size_t e = 0u; e < query->effect_count; e++) {
        if (query->effects[e].removal || !space_is_set(query->effects[e].target))
            return false;
    }
    NativeQueryProjectionRead read = {.query = query, .complete = true};
    for (size_t i = 0u; i < query->pattern_count; i++) {
        bool complete;
        bool unread = atom_graph_any_checked(query->patterns[i],
            native_query_unread_variable, native_query_closed_node, &read,
            NATIVE_QUERY_TEMPLATE_NODES, &complete);
        if (!complete || !read.complete)
            return false;
        if (unread)
            return true;
    }
    return false;
}

/* Whether an instance, the ids of its LEN columns, meets leg LEG read
 * under some key it was read with: a column the leg fixes holds the same
 * atom, the columns bound before it form such a key, and the columns of
 * one of its own variables agree.  Values whose equality is not their
 * identity are not told apart: a key holding one meets. */
static bool native_query_afresh_meets(NativeQueryLoops *loops, size_t leg,
                                      const AtomId *columns, size_t len) {
    const NativeQueryLeg *read = &loops->legs[leg];
    const NativeQueryKeys *keys = &loops->keys[leg];
    if (len != read->len)
        return false;
    AtomId key[NATIVE_QUERY_LEG_ARITY];
    size_t width = 0u;
    bool unknown = false;
    for (CettaExprIndex c = 0u; c < read->len; c++) {
        bool exact = native_query_exact_value(loops, columns[c]);
        CettaExprIndex first = keys->first[c];
        if (read->slot[c] == SIZE_MAX) {
            if (exact && read->fixed[c] != CETTA_ATOM_ID_NONE &&
                columns[c] != read->fixed[c])
                return false;
        } else if (width < keys->width && keys->columns[width] == c) {
            unknown |= !exact;
            key[width++] = columns[c];
        } else if (first != c && exact && columns[c] != columns[first] &&
                   native_query_exact_value(loops, columns[first])) {
            return false;
        }
    }
    return unknown || native_query_keys_contain(keys, key);
}

/* Whether no instance of an effect meets a leg read afresh under a key it
 * was read with: then every such read saw the atoms the query began with,
 * as the loops did, and the effects are those the dialect makes
 * (CettaNativeQuery.afresh).  The first leg is read once, before any
 * effect. */
static bool native_query_afresh_unmet(NativeQueryRun *run) {
    NativeQueryLoops *loops = run->loops;
    const CettaNativeQuery *query = run->query;
    if (!query->afresh)
        return true;
    if (!loops || !loops->keys)
        return false;
    AtomId columns[NATIVE_QUERY_LEG_ARITY];
    for (size_t effect = 0u; effect < query->effect_count; effect++) {
        const NativeQueryIds *made = &run->waiting[effect];
        for (size_t leg = 1u; leg < loops->leg_count; leg++) {
            if (!(loops->afresh >> leg & 1u) || !loops->keys[leg].read ||
                loops->legs[leg].space != query->effects[effect].target)
                continue;
            if (run->by_tuples[effect]) {
                uint32_t arity = native_query_effect_arity(run, effect);
                if (arity + 1u > NATIVE_QUERY_LEG_ARITY)
                    return false;
                columns[0] = run->effects[effect].nodes[1].id;
                for (size_t i = 0u; i + arity <= made->len; i += arity) {
                    memcpy(columns + 1u, made->ids + i,
                           arity * sizeof(*columns));
                    if (native_query_afresh_meets(loops, leg, columns,
                                                  arity + 1u))
                        return false;
                }
                continue;
            }
            for (size_t i = 0u; i < made->len; i++) {
                AtomId id = made->ids[i];
                const CettaTermHdr *header = tu_hdr(loops->universe, id);
                if (!header)
                    return false;
                if (header->tag != ATOM_EXPR) {
                    if (header->tag == ATOM_VAR)
                        return false;
                    continue;
                }
                if (tu_has_vars(loops->universe, id))
                    return false;
                size_t len = tu_arity(loops->universe, id);
                if (len != loops->legs[leg].len)
                    continue;
                for (size_t c = 0u; c < len; c++)
                    columns[c] = tu_child(loops->universe, id, c);
                if (native_query_afresh_meets(loops, leg, columns, len))
                    return false;
            }
        }
    }
    return true;
}

/* Make the deferred effects: every removal, then every addition, in
 * chunks.  That is one of the solutions' orders only when no addition
 * undoes a removal; otherwise the outcome depends on the order, and the
 * ordinary path makes the effects in its own (false, having made none).
 * So it is when an effect may have changed an atom a leg read afresh. */
static bool native_query_make_deferred(NativeQueryRun *run) {
    const CettaNativeQuery *query = run->query;
    if (!native_query_disjoint(run) || !native_query_afresh_unmet(run))
        return false;
    for (int pass = 0; pass < 2; pass++) {
        for (size_t effect = 0u; effect < query->effect_count; effect++) {
            if (query->effects[effect].removal != (pass == 0))
                continue;
            const NativeQueryIds *ids = &run->waiting[effect];
            if (run->by_tuples[effect]) {
                uint32_t arity = native_query_effect_arity(run, effect);
                size_t facts = ids->len / arity;
                for (size_t first = 0u; first < facts;
                     first += NATIVE_QUERY_CHUNK) {
                    size_t count = facts - first < NATIVE_QUERY_CHUNK
                        ? facts - first : NATIVE_QUERY_CHUNK;
                    if (!native_query_hand_tuples(run, effect,
                                                  ids->ids + (size_t)arity * first,
                                                  count))
                        return false;
                }
                continue;
            }
            for (size_t first = 0u; first < ids->len;
                 first += NATIVE_QUERY_CHUNK) {
                size_t count = ids->len - first < NATIVE_QUERY_CHUNK
                    ? ids->len - first : NATIVE_QUERY_CHUNK;
                if (!native_query_apply_ids(run, effect, ids->ids + first,
                                            count))
                    return false;
            }
        }
    }
    return true;
}

/* The first weight suffices to retain the only possible singleton.
 * Wait for exhaustion before allocating its template instance. */
typedef struct {
    AtomId values[NATIVE_QUERY_VARIABLES];
    size_t slots;
    bool seen;
} NativeQueryFirst;

static bool native_query_first(void *ctx, const AtomId *values, uint64_t weight) {
    NativeQueryFirst *first = ctx;
    if (!first->seen && weight == 1u)
        memcpy(first->values, values, first->slots * sizeof(*values));
    first->seen = true;
    return true;
}

CettaNativeQueryStatus cetta_native_query_probe(
    Space *space, Arena *arena, Atom *const *patterns, size_t count,
    uint64_t limit, Atom *singleton, CettaNativeQueryProbe *out) {
    if (!space || !arena || !patterns || !out || !limit || count < 2u ||
        count > NATIVE_QUERY_LEGS || !space->native.universe ||
        !cetta_native_query_enabled() || cetta_kernel_requested() == CETTA_KERNEL_X86 ||
        (singleton && limit < 2u) || space_is_priority(space) ||
        space_reads_type_evidence(space) || space_has_marks(space) ||
        space_has_dependencies(space) ||
        space_match_backend_index_forced_without_atoms(space))
        return CETTA_NATIVE_QUERY_DECLINED;
    for (size_t i = 0u; i < count; ++i)
        if (!patterns[i] || match_pattern_is_connective(patterns[i]) ||
            !native_query_read_data(patterns[i]))
            return CETTA_NATIVE_QUERY_DECLINED;
    if (space_dense_meets_patterns(space, patterns, count))
        return CETTA_NATIVE_QUERY_DECLINED;
    for (size_t i = 0u; i < count; ++i)
        if (!space_prepare_proof_read(space, patterns[i]))
            return CETTA_NATIVE_QUERY_FAILED;

    /* For absence even a file-local spelling can be an intersection key.
     * A unique answer, by contrast, must recover the actual stored rows.
     * Leave open witnesses to the occurrence cursor. */
    CettaRelationalAdmission kind = singleton ? CETTA_RELATIONAL_ADMIT_ENUMERATION
                                              : CETTA_RELATIONAL_ADMIT_FULL_QUERY;
    CettaRelationalPlan *plan = NULL;
    if (!cetta_relational_plan_prepare(space, arena, patterns, count, NULL, kind, &plan))
        return CETTA_NATIVE_QUERY_DECLINED;
    CettaNativeQueryStatus status = CETTA_NATIVE_QUERY_DECLINED;
    NativeQueryFirst first = {.slots = cetta_relational_plan_variable_count(plan)};
    NativeQueryTemplate projection;
    if (singleton) {
        if (first.slots > NATIVE_QUERY_VARIABLES || !cetta_relational_plan_ground_rows(plan))
            goto done;
        NativeQueryVariables variables = {.len = first.slots};
        for (size_t i = 0u; i < variables.len; ++i)
            variables.ids[i] = cetta_relational_plan_variable_at(plan, i);
        if (!native_query_compile(&projection, &variables, space->native.universe,
                                  arena, false, singleton))
            goto done;
    }
    status = CETTA_NATIVE_QUERY_FAILED;
    CettaNativeQueryProbe result = {0};
    CettaRelationalWork work;
    if (!cetta_relational_plan_probe(plan, space, limit, singleton ? native_query_first : NULL,
                                    &first, &result.observed, &work))
        goto done;
    if (singleton && result.observed == 1u) {
        if (!first.seen) goto done;
        size_t pos = 0u;
        result.only = native_query_instance_atom(&projection, &pos, space->native.universe,
                                                 arena, first.values);
        if (!result.only || atom_has_vars(result.only)) goto done;
    }
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_RELATIONAL_KEY_SEEKS, work.key_seeks);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_RELATIONAL_PREFIXES, work.candidate_prefixes);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_RELATIONAL_PREPARE_TUPLES,
                            cetta_relational_plan_info(plan)->scanned_tuples);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_NATIVE_QUERY_ADMISSION);
    *out = result;
    status = CETTA_NATIVE_QUERY_DONE;
done:
    cetta_relational_plan_free(plan);
    return status;
}

/* A bound or a count can read the entire conjunction from this bag.
 * A writer with an observation cut still needs the held entry.
 * File-backed overlays expose their prefix and local suffix as one
 * occurrence view. */
bool cetta_native_query_single_bag(const Space *space) {
    return space && !CETTA_COORDINATION_ACTIVE() && space_match_scan_admits(space) &&
        !space_has_dependencies(space) && space_plan_is_bag(space) &&
        !space_has_proof_image(space, SYMBOL_ID_NONE) &&
        space->match_backend.kind == SPACE_ENGINE_NATIVE;
}

/* A variable leg or head can be instantiated to a connective. Its
 * interpretation then depends on where it became a value. */
bool cetta_native_query_fixed_join(const Atom *pattern) {
    if (!pattern || pattern->kind != ATOM_EXPR || pattern->expr.len < 3u ||
        !atom_is_symbol_id(pattern->expr.elems[0], g_builtin_syms.comma))
        return false;
    for (CettaExprIndex i = 1u; i < pattern->expr.len; ++i)
        if (atom_head_symbol_id(pattern->expr.elems[i]) == SYMBOL_ID_NONE)
            return false;
    return true;
}

bool cetta_native_query_present(Space *space, Arena *arena, Atom *pattern,
                                 bool *present) {
    if (!present || !cetta_native_query_fixed_join(pattern) ||
        !cetta_native_query_single_bag(space) ||
        atom_structural_may_have_list_carrier(pattern) || space_may_have_equational_aliases(space))
        return false;
    CettaNativeQueryProbe reply;
    if (cetta_native_query_probe(space, arena, pattern->expr.elems + 1u,
            pattern->expr.len - 1u, 1u, NULL, &reply) != CETTA_NATIVE_QUERY_DONE)
        return false;
    *present = reply.observed != 0u;
    return true;
}

/* How many elements of a pattern are no variable. */
static size_t native_query_fixed(const Atom *pattern) {
    size_t fixed = 0u;
    for (CettaExprIndex c = 0u; pattern->kind == ATOM_EXPR && c < pattern->expr.len; c++)
        fixed += pattern->expr.elems[c]->kind != ATOM_VAR;
    return fixed;
}

/* The variables whose values the query's answers, effects and conditions
 * read. False when there are more than a view holds. */
static bool native_query_observed(const CettaNativeQuery *query,
                                  NativeQueryVariables *seen) {
    Atom *const single[] = {query->template_atom, query->guard_pattern,
                            query->else_atom, query->distinct_key};
    bool all = true;
    for (size_t i = 0u; all && i < sizeof(single) / sizeof(*single); i++)
        all = !single[i] || native_query_nested_variables(seen, single[i]);
    for (size_t i = 0u; all && query->effects && i < query->effect_count; i++)
        all = !query->effects[i].data ||
            native_query_nested_variables(seen, query->effects[i].data);
    for (size_t i = 0u; all && query->filters && i < query->filter_count; i++)
        all = native_query_nested_variables(seen, query->filters[i].left) &&
            native_query_nested_variables(seen, query->filters[i].right);
    for (size_t i = 0u; all && query->inert_heads && i < query->inert_head_count; i++)
        all = native_query_nested_variables(seen, query->inert_heads[i]);
    return all;
}

bool cetta_native_query_selective(Atom *const *patterns, size_t pattern_count) {
    for (size_t i = 0u; i < pattern_count; i++)
        if (native_query_fixed(patterns[i]) >= 2u)
            return true;
    return false;
}

bool cetta_native_query_count(Space *space, Arena *scratch,
                               Atom *const *patterns, size_t pattern_count,
                               const Bindings *seed, uint64_t read_limit,
                               uint64_t *count_out) {
    if (!space || !scratch || !patterns || !count_out || pattern_count == 0u ||
        pattern_count > NATIVE_QUERY_LEGS || space_has_dependencies(space) ||
        space_dense_deep_meets(space, patterns, pattern_count))
        return false;
    Atom *bound[NATIVE_QUERY_LEGS];
    for (size_t p = 0u; p < pattern_count; p++) {
        bound[p] = bindings_apply_if_vars(seed, scratch, patterns[p]);
        if (!bound[p])
            return false;
    }
    CettaNativeQuery query = {
        .source = space,
        .patterns = bound,
        .pattern_count = pattern_count,
        .template_atom = bound[0],
        .consumer = CETTA_NATIVE_QUERY_COLLECT,
        .count_only = true,
        .read_limit = read_limit,
    };
    CettaNativeQueryResult result;
    if (cetta_native_query_run(&query, scratch, &result) !=
        CETTA_NATIVE_QUERY_DONE)
        return false;
    *count_out = result.answers;
    return true;
}

/* A flat join can publish disjoint set additions in bounded chunks when
 * no later atom can require another reader. Kept flat columns already have
 * exact scalar identities (space_dense_column); inspect the remaining
 * physical candidates before entering. Other queries keep deferring. */
static bool native_query_stream_exact(const CettaNativeQuery *query,
                                      NativeQueryLoops *loops) {
    if (!query->count_only || query->effect_count != 1u ||
        !space_is_set(query->effects[0].target) ||
        query->effects[0].removal || query->effects[0].refuse_theory_heads ||
        query->snapshot || query->filter_count || query->guard_space ||
        query->inert_head_count || query->afresh || query->atoms)
        return false;
    Space *target = space_mutation_target(query->effects[0].target);
    for (size_t i = 0u; i < loops->leg_count; i++) {
        const NativeQueryLeg *leg = &loops->legs[i];
        if (leg->nested_any || leg->slot[0] != SIZE_MAX ||
            tu_kind(loops->universe, leg->fixed[0]) != ATOM_SYMBOL ||
            leg->space->overlay_base || space_has_dependencies(leg->space) ||
            target == space_mutation_target(leg->space))
            return false;
        SpaceDenseForm form;
        if (space_dense_form(leg->space,
                tu_sym(loops->universe, leg->fixed[0]), &form) &&
            (form.deep || (CettaExprLen)form.arity + 1u != leg->len))
            return false;
        CettaIndex *atom_indices = NULL;
        space_dense_reading_begin();
        CettaIndex count = space_match_candidates64(leg->space, leg->pattern,
                                                    &atom_indices);
        space_dense_reading_end();
        bool exact = true;
        for (CettaIndex atom_index = 0u; exact && atom_index < count; atom_index++) {
            AtomId id = space_match_candidate_atom_id_at64(
                leg->space, atom_indices[atom_index]);
            const CettaTermHdr *hdr = tu_hdr(loops->universe, id);
            if (!hdr || hdr->tag == ATOM_VAR) {
                exact = false;
                break;
            }
            if (hdr->tag != ATOM_EXPR ||
                tu_arity(loops->universe, id) != leg->len)
                continue;
            AtomId head = tu_child_from_header(loops->universe, hdr, 0u);
            if (tu_kind(loops->universe, head) == ATOM_SYMBOL &&
                tu_sym(loops->universe, head) !=
                    tu_sym(loops->universe, leg->fixed[0]))
                continue;
            if (tu_has_vars(loops->universe, id) ||
                !tu_plain_expr(loops->universe, id, hdr)) {
                exact = false;
                break;
            }
            for (CettaExprIndex c = 0u; exact && c < leg->len; c++) {
                AtomId part = tu_child_from_header(loops->universe, hdr, c);
                AtomKind kind = tu_kind(loops->universe, part);
                exact = (kind == ATOM_SYMBOL || kind == ATOM_GROUNDED) &&
                    term_universe_equals_only_itself(loops->universe, part, UINT32_MAX);
            }
        }
        free(atom_indices);
        if (!exact)
            return false;
    }
    return true;
}

/* A run reads its sources and its guard, asks which heads can be applied,
 * and makes its effects while it enumerates: the guards of every space it
 * touches are taken at one instant, before any is read.  So its answers are
 * one moment's, and another branch reads its effects all or none. */
static void native_query_spaces_open(CettaGuardSection *section,
                                     const CettaNativeQuery *query) {
    if (!CETTA_COORDINATION_ACTIVE())
        return;
    const Space *local[12];
    CettaGuardMode modes_local[12];
    const size_t legs = query->atoms ? 0u : query->sources ? query->pattern_count : 1u;
    const size_t effects = query->effects ? query->effect_count : 0u;
    const size_t most = legs + 2u + effects;
    const Space **spaces = most <= 12u ? local
                                       : malloc(most * sizeof(*spaces));
    CettaGuardMode *modes = most <= 12u ? modes_local
                                        : malloc(most * sizeof(*modes));
    if (!spaces || !modes) {
        fputs("fatal: CeTTa space guard set exhausted memory\n", stderr);
        abort();
    }
    size_t count = 0u;
    for (size_t i = 0u; i < legs; i++)
        spaces[count++] = query->sources ? query->sources[i] : query->source;
    spaces[count++] = query->guard_space;
    spaces[count++] = query->inert_head_count ? query->head_space : NULL;
    for (size_t i = 0u; i < count; i++)
        modes[i] = spaces[i] ? space_observation_mode(spaces[i]) : CETTA_GUARD_READ;
    for (size_t i = 0u; i < effects; i++) {
        spaces[count] = query->effects[i].target;
        modes[count++] = CETTA_GUARD_WRITE;
    }
    {
        CETTA_LOOK_COVER(asked);
        space_guard_section_enter_spaces(section, spaces, modes, count);
    }
    if (spaces != local)
        free(spaces);
    if (modes != modes_local)
        free(modes);
    if (__builtin_expect(cetta_look == NULL, 1))
        return;
    /* A look asks for the atoms the legs, the guard and the removals may
     * meet. */
    for (size_t i = 0u; !query->atoms && i < query->pattern_count; i++)
        space_look_ask_matches(query->sources ? query->sources[i]
                                              : query->source,
                               query->patterns[i]);
    space_look_ask_matches(query->guard_space, query->guard_pattern);
    if (query->inert_head_count)
        space_look_ask_definitions(query->head_space);
    for (size_t i = 0u; i < effects; i++)
        space_look_ask_matches(query->effects[i].target,
                               query->effects[i].data);
}

static bool native_query_space_composed(const Space *space) {
    return space && (space->overlay_base || space_has_dependencies(space));
}
CettaNativeQueryStatus cetta_native_query_run(
    const CettaNativeQuery *query, Arena *arena,
    CettaNativeQueryResult *result) {
    if (result)
        *result = (CettaNativeQueryResult){0};
    /* These relation-specialized match/emit kernels are C implementations.
     * Strict native selection uses the indexed general consumer, whose
     * matching and observation operations enter the shared kernel. */
    CettaKernelMode kernel=cetta_kernel_requested();
    if (kernel == CETTA_KERNEL_X86)
        return CETTA_NATIVE_QUERY_DECLINED;
    if (!query || !arena || !result || !query->source ||
        !query->patterns || query->pattern_count == 0u ||
        !query->template_atom || !cetta_native_query_enabled() ||
        query->effect_count > NATIVE_QUERY_EFFECTS ||
        (CETTA_COORDINATION_ACTIVE() &&
         query->pattern_count > NATIVE_QUERY_LEGS) ||
        (query->consumer == CETTA_NATIVE_QUERY_EFFECTS &&
         (query->effect_count == 0u || !query->effects || !query->apply)))
        return CETTA_NATIVE_QUERY_DECLINED;
    __attribute__((cleanup(cetta_guard_section_close)))
    CettaGuardSection touched = {0};
    native_query_spaces_open(&touched, query);
    TermUniverse *universe = query->source->native.universe;
    if (!universe)
        return CETTA_NATIVE_QUERY_DECLINED;
    /* A space with dependencies reads its own atoms, then each dependency's
     * own atoms, as match composes them, and an overlay its base's before its
     * own; this engine reads one space's atoms and indexes, and is not used
     * on such a space, read or guarded. */
    if (!query->atoms && native_query_space_composed(query->source))
        return CETTA_NATIVE_QUERY_DECLINED;
    for (size_t i = 0u; !query->atoms && query->sources &&
                        i < query->pattern_count; i++)
        if (native_query_space_composed(query->sources[i]))
            return CETTA_NATIVE_QUERY_DECLINED;
    if (native_query_space_composed(query->guard_space))
        return CETTA_NATIVE_QUERY_DECLINED;
    /* The engine reads a space's atoms as ids, which hold no type evidence:
     * a space keeping some beside its copies is read by match's scan,
     * which reads each copy with its own. */
    if (space_reads_type_evidence(query->source))
        return CETTA_NATIVE_QUERY_DECLINED;
    for (size_t i = 0u; query->sources && i < query->pattern_count; i++)
        if (query->sources[i] && space_reads_type_evidence(query->sources[i]))
            return CETTA_NATIVE_QUERY_DECLINED;
    /* The engine reads each pattern as the atoms it matches; a conjunction
     * or a union among them is a query over parts, which it does not read. */
    for (size_t i = 0u; i < query->pattern_count; i++)
        if (match_pattern_is_connective(query->patterns[i]))
            return CETTA_NATIVE_QUERY_DECLINED;
    /* A priority space is read through its order, which finds every atom
     * however it is stored; the general indexes this engine reads may miss a
     * list stored as cells, and the engine is not used on such a space.  A
     * stack or a queue answers in its order, which this engine, free to
     * order its solutions, does not keep: it reads one only for a count. */
    if (space_is_priority(query->source) ||
        (space_is_ordered(query->source) && !query->count_only))
        return CETTA_NATIVE_QUERY_DECLINED;
    for (size_t i = 0u; query->sources && i < query->pattern_count; i++)
        if (space_is_priority(query->sources[i]) ||
            (space_is_ordered(query->sources[i]) && !query->count_only))
            return CETTA_NATIVE_QUERY_DECLINED;
    /* A source whose atoms live only in a forced PathMap index is read
     * there, not copied out for this engine. */
    if (!query->atoms) {
        if (!query->sources &&
            (!space_match_backend_has_native_occurrences(query->source) ||
             space_match_backend_index_forced_without_atoms(query->source)))
            return CETTA_NATIVE_QUERY_DECLINED;
        for (size_t i = 0u; query->sources && i < query->pattern_count; i++)
            if (!space_match_backend_has_native_occurrences(query->sources[i]) ||
                space_match_backend_index_forced_without_atoms(query->sources[i]))
                return CETTA_NATIVE_QUERY_DECLINED;
    }
    /* Proof storage falls back to ordinary owned atoms before any consumer
     * effect. A refused conversion is a real allocation/storage failure. */
    for (size_t i = 0u; !query->atoms && i < query->pattern_count; i++) {
        Space *read = query->sources ? query->sources[i] : query->source;
        if (!space_prepare_proof_read(read, query->patterns[i]))
            return CETTA_NATIVE_QUERY_FAILED;
    }
    if (query->guard_space &&
        !space_prepare_proof_read(query->guard_space, query->guard_pattern))
        return CETTA_NATIVE_QUERY_FAILED;
    for (size_t i = 0u; i < query->effect_count; i++) {
        Space *target = query->effects ? query->effects[i].target : NULL;
        if (space_has_proof_image(target, SYMBOL_ID_NONE) &&
            space_settle_proof_images(target) != SPACE_PROOF_IMAGE_READY)
            return CETTA_NATIVE_QUERY_FAILED;
    }
    /* A leg over a relation of deep facts is read by the joins over facts
     * holding variables, before any atom is read the loops' way, which would
     * give the relation back to the atoms; but a relation whose facts are
     * its head over its holes, none holding a variable, is flat, and the
     * loops read it by its columns. */
    for (size_t i = 0u; !query->atoms && i < query->pattern_count; i++) {
        Space *read = query->sources ? query->sources[i] : query->source;
        if (!space_dense_deep_meets(read, &query->patterns[i], 1u) ||
            space_dense_flat_reads(read, query->patterns[i]))
            continue;
        CettaNativeQueryStatus open =
            cetta_native_open_query_run(query, arena, result);
        if (open == CETTA_NATIVE_QUERY_DONE) {
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_NATIVE_QUERY_ADMISSION);
            cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_NATIVE_QUERY_ANSWER,
                                    result->answers);
        }
        if (open != CETTA_NATIVE_QUERY_DECLINED)
            return open;
        /* The open reader owns its refusal before effects. The existing
         * atom loops also execute guarded and filtered queries; returning
         * this relation to atoms lets them retain that route when the
         * compact reader does not implement the query's guard or filter.
         * Any other refusal stays the query's, which the ordinary path
         * answers: the relation keeps its form, which one declined query
         * over a few of its facts must not cost. */
        if (!query->guard_space && query->filter_count == 0u)
            return open;
        Atom *pattern = query->patterns[i];
        SymbolId head = pattern->kind == ATOM_EXPR && pattern->expr.len &&
                pattern->expr.elems[0]->kind == ATOM_SYMBOL
            ? atom_symbol_current_id(pattern->expr.elems[0]) : SYMBOL_ID_NONE;
        space_dense_settle(read, head);
    }
    bool effects = query->consumer == CETTA_NATIVE_QUERY_EFFECTS;
    if (query->guard_space &&
        (!effects || query->atoms || !query->guard_pattern ||
         !query->else_atom == !query->else_empty ||
         query->guard_space->native.universe != universe))
        return CETTA_NATIVE_QUERY_DECLINED;
    if (query->filter_count &&
        (!query->filters ||
         query->filter_count > CETTA_NATIVE_QUERY_FILTERS ||
         !query->else_atom == !query->else_empty))
        return CETTA_NATIVE_QUERY_DECLINED;
    /* Legs read afresh are read by the loops alone, over atoms. */
    if (query->afresh && (!effects || query->atoms))
        return CETTA_NATIVE_QUERY_DECLINED;
    bool deferred = false;
    for (size_t effect = 0u; effects && effect < query->effect_count;
         effect++) {
        const CettaNativeQueryEffect *made = &query->effects[effect];
        if (!made->target || !made->data ||
            made->target->native.universe != universe)
            return CETTA_NATIVE_QUERY_DECLINED;
        deferred |= made->removal || made->refuse_theory_heads;
    }
    deferred |= query->snapshot;
    /* A filter declines a run whose values its ids cannot tell apart, which
     * must then have made no effect. */
    deferred |= query->filter_count != 0u;
    /* Patterns over several spaces join by the index loops alone, each leg
     * reading its own space's atoms. */
    bool one_space = true;
    for (size_t i = 0u; query->sources && i < query->pattern_count; i++) {
        if (!query->sources[i] ||
            query->sources[i]->native.universe != universe ||
            (query->atoms && query->sources[i] != query->source))
            return CETTA_NATIVE_QUERY_DECLINED;
        one_space = one_space && query->sources[i] == query->source;
    }

    /* A query with a pattern that an atom besides its head selects joins
     * pattern by pattern, from there, over the space's own indexes, which
     * nothing need build for it: it reads only the atoms its bindings reach.
     * Any other reads every atom of its relations anyway, and joins variable
     * by variable over sorted views of them, which bounds a dense cyclic
     * query's work by its output whatever the data.  A single pattern that
     * only its head selects joins nothing: its atoms are read as they stand. */
    for (size_t i = 0u; !query->atoms && i < query->pattern_count; i++)
        if (!query->patterns[i] || query->patterns[i]->kind != ATOM_EXPR)
            return CETTA_NATIVE_QUERY_DECLINED;
    const bool selective = !query->atoms &&
        cetta_native_query_selective(query->patterns, query->pattern_count);
    bool meets_kept = !query->atoms && one_space &&
        native_query_meets_kept(query);
    NativeQueryVariables variables = {0}, observed = {0};
    NativeQueryLoops *loops = NULL;
    CettaRelationalPlan *plan = NULL;
    CettaDenseQuery *dense_query = NULL;
    if (query->atoms) {
        /* Atoms given as a list are a value: no effect changes them. */
        if (query->pattern_count != 1u ||
            !native_query_atoms_exact(query->atoms))
            return CETTA_NATIVE_QUERY_DECLINED;
        loops = native_query_loops_new(1u);
        if (!loops)
            return CETTA_NATIVE_QUERY_DECLINED;
        loops->space = query->source;
        loops->universe = universe;
        loops->arena = arena;
        arena_init_detached(&loops->probes);
        if (query->patterns[0]->kind == ATOM_VAR) {
            loops->whole_atoms = true;
            loops->leg_count = 1u;
            variables.ids[variables.len++] = query->patterns[0]->var_id;
        } else if (!native_query_loops_prepare(loops, &variables,
                                               query->patterns, NULL, 1u,
                                               false)) {
            arena_free(&loops->probes);
            free(loops);
            return CETTA_NATIVE_QUERY_DECLINED;
        }
        /* An atom may hold an atom the universe has not met yet. */
        NativeQueryLeg *leg = &loops->legs[0];
        for (CettaExprIndex c = 0u; c < leg->len; c++) {
            if (leg->slot[c] == SIZE_MAX)
                leg->fixed[c] = term_universe_store_atom_id(
                    universe, arena, leg->pattern->expr.elems[c]);
        }
    } else if (one_space && !query->afresh && !selective &&
               query->pattern_count >= 2u &&
               (!meets_kept || native_query_projects(query)) &&
               cetta_dense_query_prepare(query->source, arena, query->patterns,
                                         query->pattern_count, &dense_query)) {
        /* Binary relations dense enough for rows of bits join by them.  A
         * guard reads alike in any order of the solutions: no effect
         * changes an atom it reads, or an insert adds each instance once. */
        variables.len = cetta_dense_query_variable_count(dense_query);
        for (size_t i = 0u; i < variables.len; i++)
            variables.ids[i] = cetta_dense_query_variable_at(dense_query, i);
    } else if (one_space && !query->guard_space && !query->afresh &&
               !selective && !meets_kept &&
               cetta_relational_plan_prepare_view(
                   query->source, arena, query->patterns, query->pattern_count,
                   native_query_observed(query, &observed)
                       ? &(CettaRelationalView){observed.ids, observed.len} : NULL,
                   &plan)) {
        variables.len = cetta_relational_plan_variable_count(plan);
        if (variables.len > NATIVE_QUERY_VARIABLES) {
            cetta_relational_plan_free(plan);
            return CETTA_NATIVE_QUERY_DECLINED;
        }
        for (size_t i = 0u; i < variables.len; i++)
            variables.ids[i] = cetta_relational_plan_variable_at(plan, i);
        /* What is added to a space whose atoms are read where they stand
         * waits until all are read: a head that takes its relation in the
         * meantime takes its earlier atoms out of the list, and those after
         * them move up. */
        for (size_t effect = 0u; cetta_relational_plan_reads_atoms(plan) &&
             effects && effect < query->effect_count; effect++)
            deferred |= space_mutation_target(query->effects[effect].target) ==
                space_mutation_target(query->source);
    } else {
        /* A selective query, or one whose atoms the plan cannot key, such as
         * atoms holding variables inside a column, which the loops read one
         * way. */
        loops = native_query_loops_new(query->pattern_count);
        if (!loops)
            return CETTA_NATIVE_QUERY_DECLINED;
        loops->space = query->source;
        loops->universe = universe;
        loops->arena = arena;
        arena_init_detached(&loops->probes);
        if (!native_query_loops_prepare(loops, &variables, query->patterns,
                                        query->sources, query->pattern_count,
                                        true) ||
            (query->afresh &&
             !native_query_afresh_prepare(loops, query->afresh))) {
            native_query_afresh_free(loops);
            arena_free(&loops->probes);
            free(loops);
            return CETTA_NATIVE_QUERY_DECLINED;
        }
        loops->read_limit = query->count_only && !effects ? query->read_limit : 0u;
        /* An atom met halfway may decline the whole query, which must then
         * have made no effect. */
        deferred |= effects && (selective || !meets_kept ||
            !native_query_stream_exact(query, loops));
    }
    size_t effect_count = effects ? query->effect_count : 0u;
    NativeQueryTemplate *templates =
        malloc(sizeof(*templates) *
               (effect_count + 4u + 2u * query->filter_count));
    NativeQueryIds *pending =
        calloc(effect_count ? effect_count : 1u, sizeof(*pending));
    NativeQueryIds *waiting =
        calloc(effect_count ? effect_count : 1u, sizeof(*waiting));
    bool *by_tuples = calloc(effect_count ? effect_count : 1u,
                             sizeof(*by_tuples));
    bool admitted = templates && pending && waiting && by_tuples &&
        native_query_compile(&templates[effect_count], &variables, universe,
                             arena, false, query->template_atom);
    /* A guard's constants are stored, so its instances are looked up by
     * ids; its other branch answers as a template does. */
    if (admitted && query->guard_space)
        admitted =
            native_query_compile(&templates[effect_count + 1u], &variables,
                                 universe, arena, true,
                                 query->guard_pattern);
    if (admitted && query->else_atom)
        admitted =
            native_query_compile(&templates[effect_count + 2u], &variables,
                                 universe, arena, false, query->else_atom);
    /* Filters' operands are made as the instances' ids are. */
    for (size_t filter = 0u; admitted && filter < query->filter_count;
         filter++)
        admitted =
            native_query_compile(&templates[effect_count + 4u + 2u * filter],
                                 &variables, universe, arena, true,
                                 query->filters[filter].left) &&
            native_query_compile(&templates[effect_count + 5u + 2u * filter],
                                 &variables, universe, arena, true,
                                 query->filters[filter].right);
    /* Under an insert, the guard's variables key the instances made. */
    bool inserting = false;
    size_t guard_slots[NATIVE_QUERY_LEG_ARITY];
    size_t guard_width = 0u;
    for (size_t effect = 0u; query->guard_space && effect < effect_count;
         effect++)
        inserting = inserting || query->effects[effect].insert;
    for (size_t node = 0u; admitted && inserting &&
         node < templates[effect_count + 1u].len; node++) {
        const NativeQueryNode *at = &templates[effect_count + 1u].nodes[node];
        if (at->kind != NATIVE_QUERY_NODE_VARIABLE)
            continue;
        bool seen = false;
        for (size_t k = 0u; !seen && k < guard_width; k++)
            seen = guard_slots[k] == at->slot;
        if (seen)
            continue;
        if (guard_width == NATIVE_QUERY_LEG_ARITY)
            admitted = false;
        else
            guard_slots[guard_width++] = at->slot;
    }
    /* A distinct query's key is made as its instances' ids, as an
     * effect's data is. */
    if (admitted && query->distinct_key)
        admitted = native_query_compile(&templates[effect_count + 3u],
                                        &variables, universe, arena, true,
                                        query->distinct_key);
    bool removes = false;
    for (size_t effect = 0u; admitted && effect < effect_count; effect++) {
        admitted = native_query_compile(&templates[effect], &variables,
                                        universe, arena, true,
                                        query->effects[effect].data);
        removes |= query->effects[effect].removal;
    }
    for (size_t effect = 0u; admitted && !removes && effect < effect_count;
         effect++) {
        by_tuples[effect] = native_query_adds_tuples(
            query, &query->effects[effect], &templates[effect]);
    }
    /* Variable heads are asked about where a declined run has made no
     * effect (it collects, or its effects wait for the end), each by the
     * slot its variable holds. */
    size_t inert_slots[4];
    size_t inert_slot_count = 0u;
    if (admitted && query->inert_head_count)
        admitted = query->head_inert && query->inert_head_count <= 4u &&
            (effect_count == 0u || deferred);
    for (size_t i = 0u; admitted && i < query->inert_head_count; i++) {
        size_t slot = query->inert_heads[i]->kind == ATOM_VAR
            ? native_query_variable(&variables,
                                    query->inert_heads[i]->var_id)
            : SIZE_MAX;
        admitted = slot != SIZE_MAX;
        inert_slots[inert_slot_count++] = slot;
    }
    if (!admitted) {
        free(templates);
        free(pending);
        free(waiting);
        free(by_tuples);
        if (loops) {
            native_query_afresh_free(loops);
            arena_free(&loops->probes);
        }
        free(loops);
        cetta_relational_plan_free(plan);
        cetta_dense_query_free(dense_query);
        return CETTA_NATIVE_QUERY_DECLINED;
    }

    NativeQueryRun run = {
        .query = query,
        .answer = &templates[effect_count],
        .effects = templates,
        .guard = query->guard_space ? &templates[effect_count + 1u] : NULL,
        .else_answer = query->else_atom ? &templates[effect_count + 2u]
                                        : NULL,
        .universe = universe,
        .arena = arena,
        .deferred = deferred,
        .pending = pending,
        .waiting = waiting,
        .by_tuples = by_tuples,
        .inert_slot_count = inert_slot_count,
        .distinct = query->distinct_key ? &templates[effect_count + 3u]
                                        : NULL,
        .loops = loops,
        .inserting = inserting,
        .inserted = {.width = guard_width},
        .filters = &templates[effect_count + 4u],
        .filter_count = query->filter_count,
    };
    memcpy(run.guard_slots, guard_slots, guard_width * sizeof(*guard_slots));
    for (size_t i = 0u; i < inert_slot_count; i++)
        run.inert_slots[i] = inert_slots[i];
    for (size_t i = 0u; i < 16u; i++)
        run.inert_seen[i] = CETTA_ATOM_ID_NONE;
    bool read_protocol = native_query_read_admitted(query);
    CettaRelationalVisit visit = read_protocol
        ? (CETTA_CHECK_ACTIVE(CETTA_CHECK_TRANSFORM_TCALC) ? native_query_read_checked : native_query_read_visit)
        : native_query_visit;
    uint64_t answers = 0u;
    bool done = false;
    bool declined = false;
    if (dense_query) {
        /* When every effect adds into a set, or inserts (each distinct
         * instance once), and no answer is read but its count, a variable
         * no effect reads is summed out: each instance is made once however
         * many solutions give it.  A guard reads its variables, which are
         * kept too, so a guard then reads each instance once, for all of
         * them: alike when no effect changes what it reads, and under an
         * insert the first takes one branch and the rest the other
         * (native_query_visit). */
        /* An empty branch answers nothing, so a count tells the branches
         * apart and each visit stands for one solution. */
        bool summed = (query->count_only || run.answer->ground) &&
            !query->else_empty;
        for (size_t effect = 0u; summed && effect < effect_count; effect++) {
            summed = !query->effects[effect].removal &&
                (space_is_set(query->effects[effect].target) ||
                 query->effects[effect].insert);
        }
        /* A distinct query answers each instance of its key once, so a
         * variable that neither the key, the effects nor the answer reads
         * is summed out too. */
        bool distinct_summed = run.distinct && !summed;
        summed = summed || run.distinct;
        bool kept[NATIVE_QUERY_VARIABLES] = {false};
        bool any_kept = false;
        for (size_t effect = 0u;
             summed && effect < effect_count + 3u + 2u * run.filter_count;
             effect++) {
            const NativeQueryTemplate *made =
                effect < effect_count ? &templates[effect]
                : effect == effect_count
                    ? (distinct_summed ? run.answer : NULL)
                : effect == effect_count + 1u ? run.distinct
                : effect == effect_count + 2u ? run.guard
                : &run.filters[effect - effect_count - 3u];
            for (size_t node = 0u; made && node < made->len; node++) {
                if (made->nodes[node].kind == NATIVE_QUERY_NODE_VARIABLE) {
                    kept[made->nodes[node].slot] = true;
                    any_kept = true;
                }
            }
        }
        CettaDenseWork work = {0};
        done = cetta_dense_query_run(dense_query, summed ? kept : NULL,
                                     visit, &run, &answers,
                                     &work);
        /* Effects that read no variable are made once for every solution:
         * into a set, once if there is one; the visit stands for them
         * all. */
        if (done && summed && effect_count && !any_kept && answers) {
            AtomId none[1] = {CETTA_ATOM_ID_NONE};
            done = visit(&run, none, answers);
        }
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_DENSE_RELATION_ADMISSION);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_DENSE_RELATION_WORD,
                                work.words);
    } else if (plan) {
        CettaRelationalWork work = {0};
        done = cetta_relational_plan_enumerate(
            plan, query->source, visit, &run, &answers, &work);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_RELATIONAL_KEY_SEEKS,
                                work.key_seeks);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_RELATIONAL_PREFIXES,
                                work.candidate_prefixes);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_RELATIONAL_PREPARE_TUPLES,
                                cetta_relational_plan_info(plan)->scanned_tuples);
    } else if (query->atoms) {
        loops->visit = visit;
        loops->context = &run;
        done = native_query_atoms_leg(loops, query->atoms);
        answers = loops->answers;
        declined = loops->declined;
    } else {
        loops->visit = visit;
        loops->context = &run;
        /* Legs read afresh keep the order they were given. */
        uint64_t shape = query->afresh ? 0u : native_query_order_recall(loops);
        done = native_query_loops_leg(loops, 0u);
        native_query_order_remember(loops, shape);
        answers = loops->answers;
        declined = loops->declined;
    }
    /* A distinct query answered once for each instance of its key it met,
     * whatever the enumeration counted; a solution whose branch answers
     * nothing is no answer. */
    if (done && read_protocol) {
        /* A projected count can be computed without visiting individual
         * frames. Submit that multiplicity as one closed observation. */
        if (!run.read_multiplicity && answers && (query->count_only || run.answer->ground)) {
            AtomId none[] = {CETTA_ATOM_ID_NONE};
            done = visit(&run, none, answers);
        }
        if (done && run.read_multiplicity != answers) {
            run.protocol_mismatch = true;
            done = false;
        }
    }
    if (run.distinct)
        answers = run.met_len;
    answers = run.unanswered <= answers ? answers - run.unanswered : 0u;
    for (size_t effect = 0u; done && !deferred && effect < effect_count;
         effect++)
        done = native_query_flush(&run, effect);
    if (done && deferred)
        done = native_query_make_deferred(&run);
    if (done && !query->count_only) {
        /* The answers' expression, built in place: a ground template is
         * every answer. */
        bool repeated = run.answer->ground && !run.guard;
        uint64_t len = repeated ? answers : run.item_len;
        Atom *collection = cetta_expr_len_mul_fits_size((CettaExprLen)len,
                                                        sizeof(Atom *))
            ? atom_expr_builder_begin(arena, (CettaExprLen)len) : NULL;
        if (collection) {
            Atom **elems = collection->expr.elems;
            if (repeated) {
                for (uint64_t index = 0u; index < len; index++)
                    elems[index] = query->template_atom;
            } else if (len) {
                memcpy(elems, run.items, sizeof(*elems) * (size_t)len);
            }
            collection = atom_expr_builder_finish(arena, collection);
        }
        result->collection = collection;
        done = collection != NULL;
    }
    bool made_effects = run.made;
    for (size_t effect = 0u; effect < effect_count; effect++) {
        free(pending[effect].ids);
        free(waiting[effect].ids);
    }
    free(pending);
    free(waiting);
    free(by_tuples);
    free(run.items);
    free(run.met);
    free(run.inserted.ids);
    free(run.inserted.slots);
    free(templates);
    if (loops) {
        free(loops->exact);
        native_query_afresh_free(loops);
        arena_free(&loops->probes);
    }
    free(loops);
    cetta_relational_plan_free(plan);
    cetta_dense_query_free(dense_query);
    if (run.protocol_mismatch) {
        result->protocol_mismatch = true;
        return CETTA_NATIVE_QUERY_FAILED;
    }
    /* Atoms the loops could not read by ids, holding variables, are read by
     * the joins over facts holding variables, when nothing was made. */
    if (!done && declined && !made_effects && !query->atoms) {
        CettaNativeQueryStatus open =
            cetta_native_open_query_run(query, arena, result);
        if (open == CETTA_NATIVE_QUERY_DONE) {
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_NATIVE_QUERY_ADMISSION);
            cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_NATIVE_QUERY_ANSWER,
                                    result->answers);
        }
        return open;
    }
    /* A query without effects can still be answered by the ordinary path. */
    if (!done)
        return made_effects ? CETTA_NATIVE_QUERY_FAILED
                                         : CETTA_NATIVE_QUERY_DECLINED;
    result->answers = answers;
    result->read_protocol = read_protocol;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_NATIVE_QUERY_ADMISSION);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_NATIVE_QUERY_ANSWER, answers);
    return CETTA_NATIVE_QUERY_DONE;
}
