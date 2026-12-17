#include "internal.h"
#include "match_decision.h"
#include "term_canon.h"
#include "activation.h"
#include "scalar_trie.h"
#include "eval.h"

/* A compiled observation of one predicate. Each source reference is a
 * position in this immutable revision, including duplicate occurrences.
 * A session has one open query, so selection scratch has one owner. */
typedef struct PlHeadIndex {
    Space rows;
    Arena views;
    Pred *pred;
    uint64_t revision;
    CettaMatchDecisionSemanticIdentity meaning;
    CettaMatchDecision *decision;
    Atom *heads[];
} HeadIndex;

/* A nested call owns its position in the predicate and its cut boundary.
 * Only its retries advance the captured generation's cursor. */
typedef struct PlInvocation {
    Atom *const *inputs;
    Cursor cursor;
} Invocation;
typedef struct {
    Goal restore;
    ChoicePoint point;
    PlFrame *frames;
    CettaCycleEquation *equations;
} Saved;

/* Values outside ordinary constructor syntax require the general graph
 * importer. Neither a partial admission nor a probe executes any goal. */
static bool indirect(const Atom *a, void *ctx) {
    (void)ctx;
    switch (a->kind) {
    case ATOM_SYMBOL:
        return !cetta_scalar_trie_valid_utf8((const uint8_t *)symbol_bytes(g_symbols, a->sym_id),
                                             symbol_len(g_symbols, a->sym_id));
    case ATOM_VAR: return false;
    case ATOM_EXPR:
        return a->expr.len < 2 || a->expr.len > PL_MAX_ARITY + 1 || !a->expr.elems[0] ||
               a->expr.elems[0]->kind != ATOM_SYMBOL;
    case ATOM_GROUNDED:
        return a->ground.gkind != GV_INT &&
               (a->ground.gkind != GV_FLOAT || !isfinite(a->ground.fval));
    }
    return true;
}
static bool accepts(SymbolId head, uint32_t arity, const Atom *leaf) {
    if (leaf)
        return !indirect(leaf, NULL);
    if (!head || arity > PL_MAX_ARITY)
        return false;
    if (!arity && !symbol_eq_cstr(g_symbols, head, "[]"))
        return false;
    return cetta_scalar_trie_valid_utf8((const uint8_t *)symbol_bytes(g_symbols, head),
                                        symbol_len(g_symbols, head));
}
static bool ordinary(Pl *p, const Atom *root) {
    if (root && atom_structural_has_rational(root)) {
        CettaTermMatchStatus status = term_graph_check_compounds((Atom *)root, p->lists, accepts);
        if (status == CETTA_TERM_MATCH_NO_MEMORY)
            pl_exhausted();
        return status == CETTA_TERM_MATCH_OK;
    }
    bool complete = false;
    if (!root)
        return false;
    bool outside = atom_graph_any_checked(root, indirect, NULL, NULL, SIZE_MAX, &complete);
    if (!complete)
        pl_exhausted();
    return !outside;
}

size_t pl_scan_bytes(const struct PlScan *s) {
    return s ? sizeof(*s) + arena_accounted_live_bytes(&s->terms) +
                   bindings_builder_owned_vector_bytes(&s->search.bindings)
             : 0;
}
/* Callers keep each published slot alive in the arena. Consecutive
 * clause entries can issue new coordinates in one namespace. Close
 * it on retry, so siblings do not grow a discarded slot vector. */
static void close_locals(Scan *s) {
    if (!cetta_frame_identity_is_none(s->locals)) {
        cetta_frame_identity_release(s->locals);
        s->locals = CETTA_FRAME_IDENTITY_NONE;
    }
}
static void free_scan(Scan *s) {
    if (!s)
        return;
    term_graph_assumptions_free(&s->numbers);
    close_locals(s);
    search_context_free(&s->search);
    arena_free(&s->terms);
    free(s);
}
void pl_close_scan(Pl *p) {
    free_scan(p->run.scan);
    p->run.scan = NULL;
}
static Scan *new_scan(void) {
    Scan *s = calloc(1, sizeof(*s));
    if (!s || !arena_try_init_detached(&s->terms)) {
        free(s);
        return NULL;
    }
    arena_set_block_recycling(&s->terms, true);
    if (!search_context_init(&s->search, NULL, &s->terms)) {
        arena_free(&s->terms);
        free(s);
        return NULL;
    }
    return s;
}
/* The input to a meta-call can contain already bound variables.
 * A variable still open at entry remains an implicit call/1 with
 * its own delimiter, even if an earlier conjunct later binds it. */
static bool open_control(Name name, unsigned arity) {
    Op op = pl_control_opcode(name, arity);
    return pl_branch(op) || op == META || op == NEGATE ||
           (arity >= 2 && arity <= 8 && !strcmp(name, "call"));
}
static Op syntax_opcode(const Atom *a) {
    if (a->kind == ATOM_VAR)
        return META;
    bool symbol = a->kind == ATOM_SYMBOL;
    SymbolId id = symbol ? a->sym_id : a->expr.elems[0]->sym_id;
    Name name = symbol_bytes(g_symbols, id);
    if (strlen(name) != symbol_len(g_symbols, id))
        return CALL;
    return pl_control_opcode(name, symbol ? 0 : a->expr.len - 1);
}
/* A large shared spine or an invalid goal goes to the existing
 * validating normalizer before any branch can consume an effect. */
static bool valid_spine(const Atom *a, unsigned *remaining) {
    if (!*remaining)
        return false;
    --*remaining;
    if (a->kind == ATOM_VAR || a->kind == ATOM_SYMBOL)
        return true;
    if (a->kind != ATOM_EXPR || indirect(a, NULL))
        return false;
    if (!pl_branch(syntax_opcode(a)))
        return true;
    return valid_spine(a->expr.elems[1], remaining) && valid_spine(a->expr.elems[2], remaining);
}
static bool syntax_ready(const Atom *a) {
    unsigned remaining = 1024;
    return valid_spine(a, &remaining);
}
Goal *pl_syntax_goal(Pl *p, Atom *value, Goal *rest, size_t cut) {
    Op op = syntax_opcode(value);
    if (op == CALL || op == META || op == NEGATE)
        op = ENTER_ATOMS;
    Goal *g = pl_goal(p, op, NULL, rest, NULL, cut);
    g->compiled.code = NULL;
    g->compiled.syntax = value;
    g->compiled.imported = NULL;
    return g;
}
/* Both readers choose a predicate, a structural primitive or an
 * open control spine before any execution or change of authority. */
static bool admit(Pl *p, Name name, unsigned arity, Pred **pred, Op *op) {
    *pred = pl_pred(p, name, arity, false);
    if (*pred && (*pred)->defined) {
        *op = CALL;
        return true;
    }
    *pred = NULL;
    if (open_control(name, arity)) {
        *op = ENTER_ATOMS;
        return true;
    }
    *op = arity == 2 ? pl_binary_opcode(name) : CALL;
    return pl_term_operation(name, arity, *op);
}
static Scan *begin_activation(Pl *p, Pred *pred, Op op) {
    Scan *s = new_scan();
    if (!s)
        pl_exhausted();
    p->run.scan = s;
    s->constructors = p->lists;
    s->pred = pred;
    s->primitive = op;
    return s;
}
bool pl_open_scan(Pl *p, const Atom *goal, const Atom *projection) {
    if (p->symbols != g_symbols || !goal ||
        (goal->kind != ATOM_EXPR && goal->kind != ATOM_SYMBOL) || indirect(goal, NULL))
        return false;
    bool atom = goal->kind == ATOM_SYMBOL;
    SymbolId id = atom ? goal->sym_id : goal->expr.elems[0]->sym_id;
    unsigned arity = atom ? 0 : goal->expr.len - 1;
    Name name = symbol_bytes(p->symbols, id);
    Pred *pred;
    Op op;
    if (strlen(name) != symbol_len(p->symbols, id) || !admit(p, name, arity, &pred, &op) ||
        (op == ENTER_ATOMS && !syntax_ready(goal)) || !ordinary(p, goal) ||
        !ordinary(p, projection))
        return false;
    Scan *s = begin_activation(p, pred, op);
    Atom *roots[] = {(Atom *)goal, (Atom *)projection};
    if (!cetta_instantiate_frame_terms(&s->terms, roots, 2))
        pl_exhausted();
    s->goal = roots[0];
    if (pred && pred->arity)
        s->inputs = s->goal->expr.elems + 1;
    s->projection = roots[1];
    s->base = search_context_save(&s->search);
    pl_prepare(p);
    return true;
}

static void destroy_index(HeadIndex *index) {
    if (!index)
        return;
    cetta_match_decision_free(index->decision);
    arena_free(&index->views);
    space_free(&index->rows);
    free(index);
}
void pl_free_index(Pl *p) {
    destroy_index(p->heads);
    p->heads = NULL;
}

/* An integral float may alias an integer in the caller's index, and
 * the caller may distinguish the signs of zero. Both would make this
 * literal an unsafe rejection key. The matcher decides these positions.
 * All other structural coordinates remain available for discrimination. */
static CettaMatchDecisionPatternClass classify(void *ctx, uint32_t ref, const CettaExprIndex *path,
                                               uint32_t depth, Atom *term) {
    (void)ctx;
    (void)ref;
    (void)path;
    (void)depth;
    if (term->kind == ATOM_VAR)
        return CETTA_MATCH_DECISION_PATTERN_OPAQUE;
    if (term->kind == ATOM_GROUNDED && term->ground.gkind == GV_FLOAT &&
        trunc(term->ground.fval) == term->ground.fval)
        return CETTA_MATCH_DECISION_PATTERN_OPAQUE;
    return CETTA_MATCH_DECISION_PATTERN_STRUCTURAL;
}

static uint64_t presentation(void) {
    /* Keys use atom_lane_hash. A different host may hash the same
     * integer differently even though Prolog equality stays fixed. */
    return eval_current_language_id ? 1u + (uint64_t)eval_current_language_id() : 0u;
}

static HeadIndex *compile(Pl *p, Pred *pred) {
    if (pred->all.count > (SIZE_MAX - sizeof(HeadIndex)) / sizeof(Atom *))
        return NULL;
    HeadIndex *index = calloc(1, sizeof(*index) + pred->all.count * sizeof(Atom *));
    if (!index ||
        !space_try_init_with_universe(&index->rows, cetta_term_domain_universe(p->domain))) {
        free(index);
        return NULL;
    }
    if (!arena_try_init_detached(&index->views)) {
        space_free(&index->rows);
        free(index);
        return NULL;
    }
    if (!pl_fact_rows(p, pred, &index->rows))
        goto fail;
    index->pred = pred;
    index->revision = pred->revision;
    size_t count = space_length64(&index->rows);
    if (!count)
        return index;
    index->meaning = (CettaMatchDecisionSemanticIdentity){
        .language_id = CETTA_LANGUAGE_PROLOG,
        .profile_id = p->strict ? CETTA_PROFILE_PROLOG_ISO_STRICT : CETTA_PROFILE_PROLOG_ISO,
        .presentation_identity = presentation(),
        .compiler_identity = cetta_match_decision_compiler_identity(),
    };
    CettaMatchDecisionEquation *eq = calloc(count, sizeof(*eq));
    if (!eq)
        goto fail;
    for (size_t i = 0; i < count; ++i) {
        Atom *head = space_view_at64(&index->rows, i, &index->views);
        if (!head) {
            free(eq);
            goto fail;
        }
        index->heads[i] = head;
        eq[i] = (CettaMatchDecisionEquation){head, (uint32_t)i};
    }
    index->decision = cetta_match_decision_compile(
        space_read_token(&index->rows), index->meaning, eq, count, CETTA_MATCH_DECISION_DEEP, 0,
        (CettaMatchDecisionRealization){0}, classify, NULL);
    free(eq);
    if (index->decision)
        return index;
fail:
    destroy_index(index);
    return NULL;
}

/* The index selects the narrowest posting. Check other rigid arguments
 * before scheduling a retry. The budget limits work on a shared DAG.
 * Unseen coordinates and repeated variables go to the matcher. */
static bool compatible(Atom *stored, Atom *query, unsigned *remaining) {
    if (stored->kind == ATOM_VAR || query->kind == ATOM_VAR || stored == query)
        return true;
    if (query->kind != ATOM_EXPR)
        return same_leaf(stored, query);
    if (stored->kind != ATOM_EXPR || stored->expr.len != query->expr.len)
        return false;
    for (CettaExprIndex i = 0; i < query->expr.len && *remaining; i++) {
        --*remaining;
        if (!compatible(stored->expr.elems[i], query->expr.elems[i], remaining))
            return false;
    }
    return true;
}
static bool possible(void *ctx, uint32_t ref, Atom *head, Atom *query) {
    (void)ctx;
    (void)ref;
    unsigned remaining = 32;
    return compatible(head, query, &remaining);
}

static Goal *call_goal(Pl *p, Invocation *call, Goal *rest, size_t cut) {
    Goal *g = pl_goal(p, MATCH_ATOMS, NULL, rest, NULL, cut);
    g->invocation = call;
    return g;
}

static Goal *selected_inputs(Pl *p, Atom *const *inputs, Cursor cursor, Goal *rest) {
    Invocation *call = pl_raw(p->heap, sizeof(*call));
    *call = (Invocation){inputs, cursor};
    return call_goal(p, call, rest, p->run.depth);
}
static Goal *invoke_inputs(Pl *p, Pred *pred, Atom *const *inputs, Goal *rest) {
    Cursor cursor;
    pl_atom_inputs(p, pred, inputs, &cursor);
    return selected_inputs(p, inputs, cursor, rest);
}
static Goal *invocation(Pl *p, Pred *pred, Atom *value, Goal *rest) {
    return invoke_inputs(p, pred, pred->arity ? value->expr.elems + 1 : NULL, rest);
}

/* A positional matcher or decision tree needs the entire expression.
 * Ordinary indexed calls use just the argument vector, with no second
 * lookup of the predicate symbol. Build any expression before saving
 * the cursor base so retry retains the same syntax. */
static void require_goal(Pl *p, Scan *s) {
    if (s->goal)
        return;
    size_t n = s->pred->arity;
    Atom *goal = atom_expr_builder_begin(&s->terms, n + 1);
    if (!goal)
        pl_exhausted();
    goal->expr.elems[0] =
        atom_symbol_id(&s->terms, pl_spelling_id(p->symbols, &s->terms, s->pred->name));
    memcpy(goal->expr.elems + 1, s->inputs, n * sizeof(Atom *));
    s->goal = atom_expr_builder_finish(&s->terms, goal);
    if (!s->goal)
        pl_exhausted();
    s->base = search_context_save(&s->search);
}

/* Capture the visible generation at CALL, after any zero-fuel pauses.
 * A rule added between opening and entry can change the instruction
 * required. Beyond entry the same selection serves every retry. */
bool pl_scan_enter(Pl *p) {
    Scan *s = p->run.scan;
    Pred *pred = s->pred;
    if (!pred && s->primitive == ENTER_ATOMS) {
        p->run.projection = variable(p);
        p->run.todo = pl_syntax_goal(p, s->goal, NULL, 0);
        return true;
    }
    if (!pred) {
        p->run.todo = call_goal(p, NULL, NULL, 0);
        return true;
    }
    if (!pred->defined) {
        require_goal(p, s);
        bool ok = pl_import_goal(p, s->goal, s->projection);
        pl_close_scan(p);
        return ok;
    }
    if (pred->rules) {
        p->run.projection = variable(p);
        p->run.todo = invoke_inputs(p, pred, s->inputs, NULL);
        return true;
    }
    /* A flat call made entirely of holes has no discrimination key.
     * Its arguments entered together in one fresh frame. The positional
     * matcher checks linearity and the ground subject before binding. */
    s->positional = true;
    bool compound = false;
    for (unsigned i = 0; i < pred->arity; i++) {
        if (s->inputs[i]->kind != ATOM_VAR)
            s->positional = false;
        if (s->inputs[i]->kind == ATOM_EXPR)
            compound = true;
        if (compound)
            break;
    }
    if (s->positional || compound)
        require_goal(p, s);
    if (pl_atom_inputs(p, pred, s->inputs, &s->cursor) || s->positional || pred->all.count <= 1 ||
        atom_structural_has_rational(s->goal)) {
        s->indexed = true;
        p->run.todo = call_goal(p, NULL, NULL, 0);
        return true;
    }
    require_goal(p, s);
    HeadIndex *index = p->heads;
    if (!index || index->pred != pred || index->revision != pred->revision ||
        (index->decision && index->meaning.presentation_identity != presentation())) {
        pl_free_index(p);
        p->heads = index = compile(p, pred);
        if (!index)
            return false;
    }
    if (index->decision &&
        cetta_match_decision_select(index->decision, &index->rows, index->meaning, s->goal,
                                    UINT64_MAX, possible, NULL, &s->positions,
                                    &s->count) != CETTA_MATCH_DECISION_SELECT_READY)
        return false;
    p->run.todo = call_goal(p, NULL, NULL, 0);
    return true;
}

/* Only variables on the probed path need resolving. Do not copy
 * an already bound list to index its outermost constructor. */
const Atom *pl_scan_resolve(Pl *p, const Atom *term) {
    BindingValue image;
    Bindings *b = &p->run.scan->search.bindings.current;
    if (bindings_logically_empty(b))
        return term;
    if (!bindings_resolve_value_preview(b, binding_value_from_atom((Atom *)term), &image) ||
        binding_value_is_contextual(image) || !image.skeleton)
        pl_exhausted();
    return image.skeleton;
}
Atom *pl_scan_image(Pl *p, VarId id) {
    Scan *s = p->run.scan;
    Atom *value;
    if (!cetta_unify_edge(&s->search.bindings.current, s->equations, id, &value))
        pl_exhausted();
    return value;
}
/* An alternative belongs to the existing choice stack. Its saved view
 * holds no resources of its own. A cut can discard it by dropping the
 * stack entry, while retry restores values and frame identities together. */
Goal *pl_scan_save(Pl *p, Goal *resume) {
    Scan *s = p->run.scan;
    if (pl_tag(deref(p->run.projection)) != VARIABLE)
        return resume;
    ChoicePoint saved = search_context_save(&s->search);
    Saved *a = pl_raw(&s->terms, sizeof(*a));
    a->restore = (Goal){.op = RESTORE_ATOMS, .next = resume};
    a->point = saved;
    a->frames = s->frames;
    a->equations = s->equations;
    return &a->restore;
}
Goal *pl_scan_restore(Pl *p, Goal *resume) {
    Saved *a = (Saved *)resume;
    Scan *s = p->run.scan;
    Goal *next = resume->next;
    s->frames = a->frames;
    s->equations = a->equations;
    close_locals(s);
    search_context_rollback(&s->search, a->point);
    return next;
}
Goal *pl_shared_code(Pl *p, Code *code, PlFrame *frame, Goal *rest, size_t cut) {
    Op op = code->op;
    if (op == SUCCEED)
        return rest;
    if (op != BOTH && op != EITHER && op != IF && op != CUT && op != FAIL && op != ARITHMETIC)
        op = ENTER_ATOMS;
    Goal *g = pl_goal(p, op, NULL, rest, NULL, cut);
    g->compiled.code = code;
    g->compiled.frame = frame;
    return g;
}

/* The variable surviving a chain of aliases has the age of its oldest
 * member. Retain the live representatives in first-occurrence order for
 * subsequent term comparisons, including after several evacuations. */
typedef struct {
    Bindings *bindings;
    CettaVarMap live, ordered;
} Survivors;
static bool note_live(const Atom *a, void *ctx) {
    Survivors *vars = ctx;
    return a->kind == ATOM_VAR && !cetta_var_map_lookup(&vars->live, a->var_id) &&
           !cetta_var_map_add(&vars->live, a->var_id, (Atom *)a);
}
static bool remember_age(const Atom *a, void *ctx) {
    if (a->kind != ATOM_VAR)
        return false;
    Survivors *vars = ctx;
    BindingValue value;
    if (!bindings_resolve_value_preview(vars->bindings, binding_value_from_atom((Atom *)a),
                                        &value) ||
        binding_value_is_contextual(value) || !value.skeleton)
        return true;
    if (value.skeleton->kind != ATOM_VAR)
        return false;
    VarId id = value.skeleton->var_id;
    Atom *live = cetta_var_map_lookup(&vars->live, id);
    return live && !cetta_var_map_add(&vars->ordered, id, live);
}
static bool visit_variables(Atom *a, AtomTreePredicate visit, Survivors *vars) {
    bool complete = false;
    return !atom_has_vars(a) ||
           (!atom_graph_any_checked(a, visit, NULL, vars, SIZE_MAX, &complete) && complete);
}
static bool keep_ages(Scan *old, Scan *fresh, Atom *call, PlFrame **frames, size_t depth) {
    Survivors vars = {.bindings = &old->search.bindings.current};
    bool ok = visit_variables(call, note_live, &vars) &&
              visit_variables(fresh->projection, note_live, &vars);
    if (!ok || !vars.live.len)
        goto done;
    if (old->goal)
        ok = visit_variables(old->goal, remember_age, &vars) &&
             visit_variables(old->projection, remember_age, &vars);
    for (size_t i = 0; ok && i < depth && vars.ordered.len < vars.live.len; i++) {
        PlFrame *f = frames[i];
        for (uint32_t j = 0; j < f->count && ok; j++)
            ok = !remember_age(f->slots[j], &vars);
    }
    size_t bytes = sizeof(PlFrame) + (size_t)vars.ordered.len * sizeof(Atom *);
    ok = ok && vars.live.len == vars.ordered.len && arena_try_reserve(&fresh->terms, bytes);
    if (ok) {
        PlFrame *base = arena_alloc(&fresh->terms, bytes);
        *base = (PlFrame){.count = vars.ordered.len};
        for (uint32_t i = 0; i < base->count; i++)
            base->slots[i] = vars.ordered.items[i].mapped_var;
        fresh->frames = base;
    }
done:
    cetta_var_map_free(&vars.live);
    cetta_var_map_free(&vars.ordered);
    return ok;
}

/* At a deterministic tail call there is neither a pending choice nor
 * a caller continuation. Copy the next goal and the answer template in
 * one relocation session before releasing either of their old owners. */
static Atom *evacuate(Pl *p, Atom *call) {
    Scan *old = p->run.scan;
    Bindings *b = &old->search.bindings.current;
    Atom *goal, *answer;
    if (old->equations) {
        /* Seal the two roots together before the variables that identified
         * their shared constructors disappear. Applying a substitution
         * separately can add a finite prefix to a cycle carried by CALL. */
        Atom *pair = atom_expr3(&old->terms, atom_symbol_id(&old->terms, old->constructors.cell),
                                call, old->projection);
        Atom *graph = cetta_unify_graph(&old->search, pair, old->equations, old->constructors);
        Atom *roots = term_graph_open_compound(&old->terms, graph, old->constructors);
        if (!roots || roots->kind != ATOM_EXPR || roots->expr.len != 3)
            pl_exhausted();
        goal = term_graph_open_compound(&old->terms, roots->expr.elems[1], old->constructors);
        answer = roots->expr.elems[2];
    } else {
        goal = bindings_apply_graph(b, &old->terms, call);
        answer = bindings_apply_graph(b, &old->terms, old->projection);
    }
    if (!goal || !answer)
        pl_exhausted();
    size_t depth;
    ArenaMark mark = arena_mark(&p->scratch);
    PlFrame **frames = pl_frame_order(p, old->frames, &depth);
    Scan *fresh = new_scan();
    if (!fresh)
        pl_exhausted();
    AtomDeepCopySession *copy = atom_deep_copy_session_new(&fresh->terms);
    Atom *next = copy ? atom_deep_copy_session_copy(copy, goal) : NULL;
    fresh->projection = next ? atom_deep_copy_session_copy(copy, answer) : NULL;
    atom_deep_copy_session_free(copy);
    if (!fresh->projection || !keep_ages(old, fresh, next, frames, depth)) {
        free_scan(fresh);
        pl_exhausted();
    }
    arena_reset(&p->scratch, mark);
    fresh->constructors = old->constructors;
    fresh->primitive = old->primitive;
    p->run.scan = fresh;
    free_scan(old);
    p->run.todo = NULL;
    pl_reset(p, p->load_mark);
    p->run.projection = variable(p);
    for (size_t i = 0; i < p->run.vars.len; i++)
        p->run.vars.items[i].var = variable(p);
    if (pl_reclaim_due(p))
        pl_collect_clauses(p, 0);
    p->collect_after = fresh->terms.live_bytes * 2 + (1u << 20);
    return next;
}

/* Prepare the target once, in the binding state at call entry.
 * Its predicate cursor opens on the following transition. */
static Goal *meta_target(Pl *p, Goal *g, Op op, Atom *value, Atom *const *extra, unsigned n) {
    Scan *s = p->run.scan;
    if (value->kind == ATOM_VAR)
        value = (Atom *)pl_scan_resolve(p, value);
    if (value->kind != ATOM_SYMBOL && (value->kind != ATOM_EXPR || indirect(value, NULL)))
        return NULL;
    if (n) {
        bool symbol = value->kind == ATOM_SYMBOL;
        size_t used = symbol ? 1 : value->expr.len;
        if (used + n > PL_MAX_ARITY + 1)
            return NULL;
        Atom *call = atom_expr_builder_begin(&s->terms, used + n);
        if (!call)
            pl_exhausted();
        if (symbol)
            call->expr.elems[0] = value;
        else
            memcpy(call->expr.elems, value->expr.elems, used * sizeof(Atom *));
        memcpy(call->expr.elems + used, extra, n * sizeof(Atom *));
        value = atom_expr_builder_finish(&s->terms, call);
        if (!value)
            pl_exhausted();
    }
    if (pl_branch(syntax_opcode(value))) {
        value = bindings_apply_graph(&s->search.bindings.current, &s->terms, value);
        if (!value)
            pl_exhausted();
        if (!syntax_ready(value))
            return NULL;
    }
    Goal *ready = pl_goal(p, op, NULL, g->next, NULL, g->cut);
    ready->target = pl_syntax_goal(p, value, NULL, 0);
    return ready;
}

/* The leftmost call in a straight-line prefix can supply its fresh
 * outputs directly. Until that call no goal or choice can observe
 * the local slots. A later use, repeated output or branch needs the
 * ordinary activation instead. */
enum { INPUT_LIMIT = 32 };
static bool starts_locals(Code *code, uint32_t given, uint32_t count) {
    while (code->op == BOTH)
        code = code->left;
    if (code->op != CALL || pl_arity(code->term) > INPUT_LIMIT)
        return false;
    uint32_t next = given;
    for (unsigned i = 0; i < pl_arity(code->term); i++) {
        Term *arg = raw_arg(code->term, i);
        if (pl_tag(arg) != VARIABLE)
            return false;
        uint32_t v = pl_variable_id(arg);
        if (v >= given && v != next++)
            return false;
    }
    return next == count;
}
void pl_fresh_slots(Scan *s, PlFrame *f, uint32_t start) {
    if (start >= f->count)
        return;
    if (cetta_frame_identity_is_none(s->locals) && !cetta_frame_identity_acquire(&s->locals))
        pl_exhausted();
    for (uint32_t i = start; i < f->count; ++i) {
        uint32_t slot;
        if (!cetta_frame_identity_new_slot(s->locals, 0, &slot))
            pl_exhausted();
        VarId id = var_epoch_id(var_id_from_base(slot), s->locals);
        f->slots[i] = atom_var_with_literal(&s->terms, "_", id);
        if (!f->slots[i])
            pl_exhausted();
    }
}
/* The reader numbers its slots from one in a fresh frame. Present the
 * complete schema before saving the first choice, so a retry restores
 * values within the same frame and never rebuilds its presentation. */
static void register_slots(Pl *p, Scan *s, PlFrame *f) {
    if (bindings_frame_schema_len(p->reader_schema) != f->count) {
        ArenaMark mark = arena_mark(&p->scratch);
        VarId *ids = pl_raw(&p->scratch, (size_t)f->count * sizeof(*ids));
        for (uint32_t i = 0; i < f->count; i++)
            ids[i] = var_id_from_base((uint64_t)i + 1);
        BindingsFrameSchema *next = bindings_frame_schema_new_presented(ids, f->slots, f->count);
        arena_reset(&p->scratch, mark);
        if (!next)
            pl_exhausted();
        bindings_frame_schema_release(p->reader_schema);
        p->reader_schema = next;
    }
    if (!bindings_builder_register_complete_frame_schema(search_context_builder(&s->search),
                                                         p->reader_schema,
                                                         var_epoch_suffix(f->slots[0]->var_id)))
        pl_exhausted();
}
/* The reader has already inventoried its variables in lexical order.
 * Give them one activation and build the call directly in its arena.
 * The output projection is the single slot, or a list of slots. */
bool pl_open_parsed(Pl *p, Term *query) {
    if (g_symbols != p->symbols || pl_tag(query) != FUNCTOR)
        return false;
    Pred *pred;
    Op op;
    if (!admit(p, pl_name(query), pl_arity(query), &pred, &op))
        return false;
    if (op == ENTER_ATOMS && pl_branch(pl_control_opcode(pl_name(query), pl_arity(query)))) {
        /* Validate the unchosen arms too. Keep exceptions pending for
         * next() on the same boundary as any other query. */
        query = pl_goal_term(p, query);
        if (!query) {
            Term *error = p->error;
            pl_prepare(p);
            p->error = error;
            return true;
        }
    }
    Scan *s = begin_activation(p, pred, op);
    size_t n = p->run.vars.len;
    if (n > UINT32_MAX || n > (SIZE_MAX - sizeof(PlFrame)) / sizeof(Atom *))
        pl_exhausted();
    PlFrame *frame = pl_raw(&s->terms, sizeof(*frame) + n * sizeof(Atom *));
    frame->count = n;
    if (n) {
        pl_fresh_slots(s, frame, 0);
        close_locals(s);
    }
    bool direct = n == 1 && pred && !pred->rules;
    if (pred && pred->arity) {
        frame->parent = NULL;
        frame->pending = 0;
        s->frames = frame;
        s->inputs = pl_raw(&s->terms, (size_t)pred->arity * sizeof(*s->inputs));
        for (unsigned i = 0; i < pred->arity; i++) {
            s->inputs[i] = pl_reader_atom(p, &s->terms, raw_arg(query, i), frame);
            if (s->inputs[i]->kind == ATOM_EXPR)
                direct = false;
        }
    } else
        s->goal = pl_reader_atom(p, &s->terms, query, frame);
    /* A flat fact can return its only slot without a write. If a
     * later edit introduces a rule, the builder admits the frame on
     * demand as for any other fresh activation. */
    if (n && !direct)
        register_slots(p, s, frame);
    if (n == 1)
        s->projection = frame->slots[0];
    else {
        s->projection = atom_symbol_id(&s->terms, s->constructors.nil);
        Atom *dot = n ? atom_symbol_id(&s->terms, s->constructors.cell) : NULL;
        while (n)
            s->projection = atom_expr3(&s->terms, dot, frame->slots[--n], s->projection);
    }
    if (!s->projection || (!s->goal && !s->inputs))
        pl_exhausted();
    s->base = search_context_save(&s->search);
    pl_prepare(p);
    return true;
}

/* Only this first call can fill the fresh slots. All earlier choices
 * predate the frame, and retry undoes all uses of its outputs. Keep the
 * cursor at its original generation and the known inputs unchanged.
 * A MATCH_ATOMS goal carrying a template in term points to the
 * invocation at the start of this record. */
typedef struct {
    Invocation invocation;
    PlFrame *frame;
    uint32_t given;
    Atom *args[];
} FirstCall;

static bool supply_locals(Pl *p, Clause *c, Term *call, PlFrame *f, Atom *const *args) {
    Atom *head = pl_clause_head(p, c, &p->run.scan->terms);
    if (!head)
        pl_exhausted();
    for (unsigned i = 0; i < pl_arity(call); i++) {
        Atom *image = head->expr.elems[i + 1];
        if (!args[i])
            f->slots[pl_variable_id(raw_arg(call, i))] = image;
        else if (!same_leaf(args[i], image))
            return false;
    }
    return true;
}
static int first_inputs(Pl *p, Pred *pred, Goal *g, PlFrame *f, uint32_t given) {
    Term *call = g->compiled.code->term;
    Atom *args[INPUT_LIMIT];
    for (uint32_t i = 0; i < pred->arity; i++) {
        uint32_t v = pl_variable_id(raw_arg(call, i));
        Atom *a = v < given ? f->slots[v] : NULL;
        if (a && a->kind == ATOM_VAR)
            a = (Atom *)pl_scan_resolve(p, a);
        if (a && a->kind != ATOM_SYMBOL &&
            (a->kind != ATOM_GROUNDED ||
             (a->ground.gkind != GV_INT && a->ground.gkind != GV_FLOAT)))
            return -1;
        args[i] = a;
    }
    Cursor cur;
    pl_atom_inputs(p, pred, args, &cur);
    Clause *c = pl_take(&cur);
    if (!c)
        return 0;
    if (c->slots || c->code != &p->fact)
        return -1;
    if (cur.exact || cur.wild) {
        size_t bytes = pred->arity * sizeof(Atom *);
        FirstCall *r = pl_raw(p->heap, sizeof(*r) + bytes);
        r->invocation = (Invocation){r->args, cur};
        r->frame = f;
        r->given = given;
        memcpy(r->args, args, bytes);
        Goal *retry = call_goal(p, &r->invocation, g->next, p->run.depth);
        retry->term = call;
        pl_choice(p, retry);
    }
    return supply_locals(p, c, call, f, args);
}

static void body_slots(Scan *s, Clause *c, PlFrame *frame) {
    frame->count = c->slots;
    size_t given = c->head_slots, n = c->slots;
    if (n > given) {
        if (c->computed_locals)
            memset(frame->slots + given, 0, (n - given) * sizeof(*frame->slots));
        else if (starts_locals(c->code, given, n))
            frame->pending = n - given;
        else
            pl_fresh_slots(s, frame, given);
    }
}
static Goal *open_body(Pl *p, Scan *s, Clause *c, Atom *const *inputs, Goal *rest, size_t cut) {
    if (c->code == &p->fact)
        return rest;
    size_t n = c->slots;
    PlFrame *frame = pl_raw(&s->terms, sizeof(*frame) + n * sizeof(Atom *));
    frame->pending = 0;
    frame->parent = s->frames;
    s->frames = frame;
    if (c->head_slots)
        memcpy(frame->slots, inputs, c->head_slots * sizeof(Atom *));
    body_slots(s, c, frame);
    return pl_shared_code(p, c->code, frame, rest, cut);
}
/* Select once on entry. A deterministic positional tail call
 * consumes its operands immediately. A retry or a non-positional
 * head retains the argument vector under the cursor's checkpoint. */
static Goal *frame_call(Pl *p, Pred *pred, Goal *g, Term *term) {
    Scan *s = p->run.scan;
    uint32_t n = pred->arity;
    Atom *local[INPUT_LIMIT];
    Atom **args = n <= INPUT_LIMIT ? local : pl_raw(&s->terms, (size_t)n * sizeof(*args));
    for (uint32_t i = 0; i < n; i++) {
        Term *a = raw_arg(term, i);
        args[i] = pl_tag(a) == VARIABLE ? g->compiled.frame->slots[pl_variable_id(a)]
                                        : pl_frame_atom(p, &s->terms, a, g->compiled.frame);
    }
    Cursor cur;
    pl_atom_inputs(p, pred, args, &cur);
    if (!p->run.depth && !g->next) {
        Cursor probe = cur;
        Clause *c = pl_take(&probe);
        if (!c) {
            g->op = FAIL;
            return g;
        }
        if (c->distinct_variables && !probe.exact && !probe.wild) {
            g->op = SUCCEED;
            g->next = open_body(p, s, c, args, NULL, 0);
            return g;
        }
    }
    if (args == local) {
        args = n ? pl_raw(&s->terms, (size_t)n * sizeof(*args)) : NULL;
        if (n)
            memcpy(args, local, (size_t)n * sizeof(*args));
    }
    return selected_inputs(p, args, cur, g->next);
}

static Goal *materialize_goals(Pl *p, Goal *g) {
    Scan *s = p->run.scan;
    pl_import_frames(p, s->goal, s->projection, s->frames);
    Goal *next = pl_cell_goals(p, g);
    /* No instruction can retry inside the shared prefix once its last
     * choice is gone. The cell continuation then owns every live value. */
    if (!p->run.depth) {
        p->run.projection = p->run.vars.len ? NULL : arg(deref(p->run.projection), 0);
        pl_close_scan(p);
    }
    return next;
}

static Goal *enter_syntax(Pl *p, Goal *g, bool pressure) {
    Atom *goal = g->compiled.syntax;
    if (goal->kind == ATOM_VAR) {
        Goal *target = pressure ? NULL : meta_target(p, g, META, goal, NULL, 0);
        return target ? target : materialize_goals(p, g);
    }
    bool symbol = goal->kind == ATOM_SYMBOL;
    SymbolId id = symbol ? goal->sym_id : goal->expr.elems[0]->sym_id;
    unsigned arity = symbol ? 0 : goal->expr.len - 1;
    Atom **args = symbol ? NULL : goal->expr.elems + 1;
    Name name = symbol_bytes(p->symbols, id);
    if (strlen(name) != symbol_len(p->symbols, id))
        return materialize_goals(p, g);
    Pred *pred = pl_pred(p, name, arity, false);
    if (pred && pred->defined) {
        if (!pressure)
            return invocation(p, pred, goal, g->next);
        if (!p->run.depth && !g->next)
            return invocation(p, pred, evacuate(p, goal), NULL);
    } else {
        Op op = arity == 2 ? pl_binary_opcode(name) : CALL;
        if (pl_term_operation(name, arity, op)) {
            bool ok = pl_apply_term(p, name, arity, op, args);
            return pl_goal(p, ok ? SUCCEED : FAIL, NULL, g->next, NULL, g->cut);
        }
        if (!pressure && open_control(name, arity)) {
            Goal *target =
                meta_target(p, g, pl_control_opcode(name, arity) == NEGATE ? NEGATE : META, args[0],
                            args + 1, arity - 1);
            if (target)
                return target;
        }
    }
    return materialize_goals(p, g);
}

/* Resolve a call on entry, never when preparing its left neighbour.
 * A cell primitive consumes the remaining goals once. An earlier choice
 * still owns its unmodified goals and saved binding checkpoint. */
Goal *pl_scan_prepare(Pl *p, Goal *g) {
    Scan *s = p->run.scan;
    Code *code = g->compiled.code;
    if (!code)
        return enter_syntax(p, g,
                            p->heap->live_bytes + s->terms.live_bytes > p->collect_after ||
                                pl_reclaim_due(p));
    Term *t = code->term;
    Pred *pred = code->op == CALL ? pl_pred(p, pl_name(t), pl_arity(t), false) : NULL;
    PlFrame *f = g->compiled.frame;
    if (f->pending) {
        uint32_t given = f->count - f->pending;
        f->pending = 0;
        if (pred && pred->defined) {
            int result = first_inputs(p, pred, g, f, given);
            if (result >= 0) {
                g->op = result ? SUCCEED : FAIL;
                return g;
            }
        }
        pl_fresh_slots(s, f, given);
    }
    bool pressure =
        p->heap->live_bytes + s->terms.live_bytes > p->collect_after || pl_reclaim_due(p);
    Goal *rest = g->next;
    if (pred && pred->defined) {
        if (!pressure)
            return frame_call(p, pred, g, t);
        if (!p->run.depth && !rest) {
            Atom *goal = pl_frame_atom(p, &s->terms, t, f);
            return invocation(p, pred, evacuate(p, goal), NULL);
        }
    } else if (code->op == CALL || pl_binary_term_op(code->op)) {
        if (pl_term_operation(pl_name(t), pl_arity(t), code->op)) {
            Atom *args[3];
            for (unsigned i = 0; i < pl_arity(t); i++)
                args[i] = pl_frame_atom(p, &s->terms, raw_arg(t, i), g->compiled.frame);
            bool ok = pl_apply_term(p, pl_name(t), pl_arity(t), code->op, args);
            return pl_goal(p, ok ? SUCCEED : FAIL, NULL, rest, NULL, g->cut);
        }
    }
    if (!pressure && (code->op == META || code->op == NEGATE ||
                      (code->op == CALL && pl_arity(t) >= 2 && pl_arity(t) <= 8 &&
                       !strcmp(pl_name(t), "call")))) {
        Atom *args[8];
        for (unsigned i = 0; i < pl_arity(t); i++)
            args[i] = pl_frame_atom(p, &s->terms, raw_arg(t, i), g->compiled.frame);
        Goal *target = meta_target(p, g, code->op == NEGATE ? NEGATE : META, args[0], args + 1,
                                   pl_arity(t) - 1);
        if (target)
            return target;
    }
    return materialize_goals(p, g);
}

/* The predicate and arity have already been selected. The argument
 * vector belongs to this invocation's choice and can be reused on retry.
 * Any failed prefix is undone by the invocation's search checkpoint. */
static bool meet_head(Scan *s, Atom *const *args, Atom *head, Atom *output) {
    /* Only the flat call of a closed fact can supply OUTPUT. No
     * other input contains it. A repeated occurrence must still
     * unify with the value supplied by the first. */
    Atom *answer = NULL;
    for (CettaExprIndex i = 1; i < head->expr.len; i++) {
        Atom *arg = args[i - 1], *value = head->expr.elems[i];
        if (output && arg == output) {
            if (!answer) {
                answer = value;
                continue;
            }
            arg = answer;
        }
        if (!meet(s, arg, value, CETTA_CYCLE_CLOSE))
            return false;
    }
    if (answer)
        s->answer = answer;
    return true;
}

/* A caller supplies the first occurrence of each template variable.
 * Only constructing a missing subterm exposes fresh slots. All repeated
 * occurrences and cyclic arguments use the ordinary graph unifier.
 * Bound direct descent, then construct the remaining pattern once.
 * Neither a list spine nor a shared template needs unbounded recursion. */
typedef struct {
    Pl *p;
    Scan *scan;
    PlFrame *frame;
    uint32_t filled, remaining;
} HeadMatch;
static void complete_head(HeadMatch *m) {
    if (m->filled < m->frame->count) {
        pl_fresh_slots(m->scan, m->frame, m->filled);
        m->filled = m->frame->count;
    }
}
static bool head_argument(HeadMatch *m, Term *pattern, Atom *arg) {
    if (pl_tag(pattern) == VARIABLE) {
        uint32_t slot = pl_variable_id(pattern);
        if (slot == m->filled) {
            m->frame->slots[m->filled++] = arg;
            return true;
        }
        if (slot > m->filled)
            pl_exhausted();
        return meet(m->scan, arg, m->frame->slots[slot], CETTA_CYCLE_CLOSE);
    }
    Pl *p = m->p;
    unsigned arity = pl_arity(pattern);
    if (arity) {
        Atom *value = arg->kind == ATOM_VAR ? (Atom *)pl_scan_resolve(p, arg) : arg;
        if (m->remaining && value->kind != ATOM_VAR && !atom_is_rational_value(value)) {
            if (value->kind != ATOM_EXPR || value->expr.len != arity + 1u)
                return false;
            SymbolId name = value->expr.elems[0]->sym_id;
            if (name == p->lists.cell ? pl_name(pattern) != p->list_cons
                                      : pl_symbol_spelling(p, name) != pl_name(pattern))
                return false;
            --m->remaining;
            for (unsigned i = 0; i < arity; ++i)
                if (!head_argument(m, raw_arg(pattern, i), value->expr.elems[i + 1]))
                    return false;
            return true;
        }
        complete_head(m);
    }
    Atom *term = pl_frame_atom(p, &m->scan->terms, pattern, m->frame);
    return meet(m->scan, arg, term, CETTA_CYCLE_CLOSE);
}

/* One caller slot per distinct variable needs no equality test.
 * Only the additional body variables then require a fresh frame.
 * Other heads supply the body slots as the matcher visits each input. */
static bool enter_rule(Pl *p, Scan *s, Goal *g, Clause *c, Atom *const *args) {
    size_t n = c->slots;
    bool fact = c->code == &p->fact;
    if (c->distinct_variables) {
        p->run.todo = open_body(p, s, c, args, g->next, g->cut);
        return true;
    }
    if (fact && !n) {
        Atom *head = pl_clause_head(p, c, &s->terms);
        if (!head)
            pl_exhausted();
        return meet_head(s, args, head, NULL);
    }
    PlFrame *frame = pl_raw(&s->terms, sizeof(*frame) + n * sizeof(Atom *));
    *frame = (PlFrame){.count = c->head_slots, .parent = s->frames};
    HeadMatch m = {p, s, frame, 0, 32};
    for (unsigned i = 0; i < pl_arity(c->head); ++i)
        if (!head_argument(&m, raw_arg(c->head, i), args[i]))
            return false;
    complete_head(&m);
    body_slots(s, c, frame);
    s->frames = frame;
    p->run.todo = pl_shared_code(p, c->code, frame, g->next, g->cut);
    return true;
}

bool pl_scan_step(Pl *p, Goal *g) {
    Scan *s = p->run.scan;
    Invocation *call = g->invocation;
    if (call) {
        Clause *c = pl_take(&call->cursor);
        if (!c)
            return false;
        bool more = call->cursor.exact || call->cursor.wild;
        if (g->term) {
            FirstCall *r = (FirstCall *)call;
            if (!c->slots && c->code == &p->fact) {
                if (more)
                    pl_choice(p, g);
                return supply_locals(p, c, g->term, r->frame, r->args);
            }
            /* A later clause may be open or have a body. Give its
             * outputs real identities before the next checkpoint. */
            pl_fresh_slots(s, r->frame, r->given);
            for (unsigned i = 0; i < pl_arity(g->term); ++i)
                if (!r->args[i])
                    r->args[i] = r->frame->slots[pl_variable_id(raw_arg(g->term, i))];
            g->term = NULL;
        }
        if (more)
            pl_choice(p, g);
        return enter_rule(p, s, g, c, call->inputs);
    }
    if (!s->pred) {
        Atom *goal = s->goal;
        return pl_apply_term(p, symbol_bytes(p->symbols, goal->expr.elems[0]->sym_id),
                             goal->expr.len - 1, s->primitive, goal->expr.elems + 1);
    }
    if (s->index) {
        close_locals(s);
        s->answer = NULL;
        s->equations = NULL;
        search_context_rollback(&s->search, s->base);
    }
    Atom *head;
    if (s->indexed) {
        Clause *clause = pl_take(&s->cursor);
        if (!clause)
            return false;
        ++s->index;
        if (s->cursor.exact || s->cursor.wild)
            pl_choice(p, g);
        if (clause->slots) {
            /* There is no following goal in a top-level fact scan.
             * Its fresh values remain in the answer until retry. */
            PlFrame *caller = s->frames;
            bool ok = enter_rule(p, s, g, clause, s->inputs);
            s->frames = caller;
            return ok;
        }
        head = pl_clause_head(p, clause, &s->terms);
        if (!head)
            pl_exhausted();
    } else {
        if (s->index >= s->count)
            return false;
        size_t at = s->index++;
        head = p->heads->heads[s->positions[at]];
        if (s->index < s->count)
            pl_choice(p, g);
    }
    if (atom_has_vars(head)) {
        Atom *instance = cetta_instantiate_frame_syntax(&s->terms, head);
        if (!instance)
            pl_exhausted();
        return meet_head(s, s->inputs, instance, NULL);
    }
    BindingsBuilder *bb = search_context_builder(&s->search);
    if (!s->goal)
        return meet_head(s, s->inputs, head,
                         s->projection->kind == ATOM_VAR ? s->projection : NULL);
    if (s->positional && s->pred->arity) {
        CettaFrameIdentity frame = var_epoch_suffix(s->goal->expr.elems[1]->var_id);
        if (match_atoms_epoch_positional_linear_builder(head, s->goal, bb, &s->terms, frame))
            return true;
        search_context_rollback(&s->search, s->base);
    }
    /* A flat predicate call can add its bindings directly. A compound
     * pattern still uses directional graph matching against the fact. */
    bool flat = true;
    for (unsigned i = 1; i <= s->pred->arity && flat; i++)
        flat = s->goal->expr.elems[i]->kind != ATOM_EXPR;
    if (flat)
        return meet(s, s->goal, head, CETTA_CYCLE_CLOSE);
    CettaTermMatch images;
    CettaTermMatchPair pair = {s->goal, head};
    CettaTermMatchStatus status = term_graph_match_compounds(
        &s->terms, &pair, 1, CETTA_TERM_MATCH_FORWARD, s->constructors, same_leaf, &images);
    if (status == CETTA_TERM_MATCH_MISMATCH)
        return false;
    if (status != CETTA_TERM_MATCH_OK)
        pl_exhausted();
    /* This top-level fact has no body or caller continuation. A
     * variable projection can take its image straight from the
     * matcher until retry releases the current answer. */
    if (s->projection->kind == ATOM_VAR) {
        for (uint32_t i = 0; i < images.count; i++)
            if (var_id_eq(s->projection->var_id, images.variables[i]->var_id)) {
                s->answer = images.values[i];
                break;
            }
        return true;
    }
    for (uint32_t i = 0; i < images.count; i++)
        if (!bindings_builder_add_var_fresh(bb, images.variables[i], images.values[i]))
            pl_exhausted();
    return true;
}

typedef struct {
    SymbolTable *source;
    CettaVarMap fresh;
} Publication;
static Atom *fresh(Arena *pool, Atom *var, uint32_t ordinal, void *ctx) {
    (void)var;
    (void)ordinal;
    (void)ctx;
    return atom_var_with_id(pool, "_", fresh_var_id());
}
static Atom *publish_leaf(Arena *pool, Atom *value, void *ctx) {
    Publication *out = ctx;
    if (value->kind == ATOM_VAR)
        return cetta_var_map_get_or_add(&out->fresh, pool, value, fresh, NULL);
    if (value->kind == ATOM_SYMBOL) {
        SymbolId id = symbol_try_intern_bytes(
            g_symbols, (const uint8_t *)symbol_bytes(out->source, value->sym_id),
            symbol_len(out->source, value->sym_id));
        return id ? atom_symbol_id(pool, id) : NULL;
    }
    return atom_deep_copy(pool, value);
}
void pl_scan_readout(Pl *p) {
    if (p->run.projection && pl_tag(deref(p->run.projection)) != VARIABLE)
        return;
    Scan *s = p->run.scan;
    if (s->equations) {
        pl_observe_term(p, s->projection, s->projection);
        return;
    }
    Atom *value = s->answer ? s->answer : s->projection;
    if (value->kind == ATOM_VAR)
        value = (Atom *)pl_scan_resolve(p, value);
    if (value->kind == ATOM_VAR)
        return;
    if (!atom_has_vars(value)) {
        pl_publish_variables(p, value);
        return;
    }
    ArenaMark mark = arena_mark(&s->terms);
    value = bindings_apply_graph(&s->search.bindings.current, &s->terms, value);
    if (!value)
        pl_exhausted();
    pl_publish_variables(p, value);
    arena_reset(&s->terms, mark);
}
static Atom *publish(Pl *p, Atom *value, Arena *dst) {
    Atom *answer = NULL;
    const CettaTermGraphRef *ref = NULL;
    Atom *const *params;
    uint32_t count;
    if (value && atom_structural_has_rational(value) &&
        (p->symbols != g_symbols || !term_graph_value_node(value, &ref, &params, &count) ||
         !term_graph_infinite(ref->graph, ref->node))) {
        answer = pl_transport_graph(p, value, dst);
    } else if (value && p->symbols == g_symbols && !atom_has_vars(value)) {
        answer = atom_deep_copy(dst, value);
    } else if (value) {
        Publication out = {.source = p->symbols};
        answer = atom_deep_copy_mapped(dst, value, publish_leaf, &out);
        cetta_var_map_free(&out.fresh);
    }
    return answer;
}
Atom *pl_scan_answer(Pl *p, Arena *dst) {
    Scan *s = p->run.scan;
    if (s->answer)
        return publish(p, s->answer, dst);
    ArenaMark mark = arena_mark(&s->terms);
    CettaTermDomainScope scope = {0};
    if (p->symbols != g_symbols && !cetta_term_domain_enter(p->domain, &scope))
        return NULL;
    Atom *value = bindings_apply_graph(&s->search.bindings.current, &s->terms, s->projection);
    if (s->equations && atom_structural_has_rational(value))
        value = cetta_unify_graph(&s->search, s->projection, s->equations, s->constructors);
    cetta_term_domain_leave(&scope);
    Atom *answer = publish(p, value, dst);
    arena_reset(&s->terms, mark);
    return answer;
}
