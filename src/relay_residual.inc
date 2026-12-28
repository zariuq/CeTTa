/* Detached one-hole contexts. Rendering never enters a suspended
 * branch or copies a work capability. Values already evaluated belong
 * to the environment, not to the syntax of an unrun instruction. */
typedef struct {
    TmMachine *observer;
    TmBranch *branch;
    TmScope *outside;
    CettaU64Index locals, cells;
    Atom **steps;
    CettaVarMap free_vars;
    Atom **env;
    size_t count, capacity;
} RelayContext;

static Atom *residual_slot(Arena *a, Atom *var, void *raw) {
    RelayContext *v = raw;
    /* A projected slot may already contain the value itself. Two
     * independent slots may hold the very same interned atom. Only
     * the binding location, never the value, identifies a capture. */
    Atom **location = NULL;
    for (TmScope *s = v->outside; s && !location; s = s->parent)
        location = scope_slot(s, var->var_id);
    Atom *source = location ? *location : var;
    if (!source) return NULL;
    if (location) {
        uint32_t i;
        if (cetta_u64_index_find(&v->locals, (uintptr_t)location, &i))
            return v->env[i]->expr.elems[0];
    } else {
        Atom *prior = cetta_var_map_lookup(&v->free_vars, var->var_id);
        if (prior) return prior;
    }
    Atom *value = bindings_apply_graph(&v->branch->bindings, a, source);
    if (!value || value->kind == ATOM_VAR) return value;
    /* A direct reference to a cell being filled in this very stack
     * denotes its binder. The reference itself never leaves the owner. */
    uint64_t cell;
    uint32_t at;
    if (v->cells.length &&
        prime_need_ref_belongs_to(value, bindings_need_view(&v->branch->bindings), &cell) &&
        cetta_u64_index_find(&v->cells, cell, &at))
        return v->steps[at]->expr.elems[1];
    if (v->count >= UINT32_MAX) return NULL;
    if (v->count == v->capacity) {
        size_t cap = v->capacity ? v->capacity * 2 : 8;
        if (cap <= v->capacity || cap > SIZE_MAX / sizeof *v->env) return NULL;
        Atom **items = realloc(v->env, cap * sizeof *items);
        if (!items) return NULL;
        v->env = items;
        v->capacity = cap;
    }
    VarId id;
    if (!fresh_var_id_try(&id)) return NULL;
    Atom *slot = atom_var_like(a, var, id);
    Atom *pair = slot ? atom_expr2(a, slot, value) : NULL;
    if (!pair) return NULL;
    if (location) {
        if (cetta_u64_index_insert(&v->locals, (uintptr_t)location, (uint32_t)v->count) !=
            CETTA_GSLT_U32_INDEX_INSERTED_V1) return NULL;
    } else if (!cetta_var_map_add(&v->free_vars, var->var_id, slot)) return NULL;
    v->env[v->count++] = pair;
    return slot;
}

static Atom *residual_code(RelayContext *v, TmCode *code, TmScope *local) {
    TmQuoteMemo memo = {.separate_binders = true};
    Atom *term = quote_at(v->observer, code, local, &memo);
    free(memo.entries);
    if (!term || !atom_has_vars(term)) return term;
    return cetta_atom_rewrite_vars(&v->observer->arena, term, residual_slot, v, true);
}

static Atom *residual_value(RelayContext *v, Atom *x) {
    return x && atom_has_vars(x) ?
        bindings_apply_graph(&v->branch->bindings, &v->observer->arena, x) : x;
}

/* Frame words are observations, not VM instructions. In Apply, the
 * prefix consists of values; evaluation of the suffix has not begun.
 * The current answer goes in between, so no distinguished hole atom
 * can collide with an ordinary argument. */
static bool residual_supported(TmContinuation *f) {
    if (f->kind == K_MEMO) return f->expected && (!f->code || !f->code->home);
    if (!f->code || f->code->home || f->arrows || f->strategy) return false;
    if (f->binding) {
        /* Registration alone needn't bind a name. Check all fields,
         * including the ones that have not been evaluated yet. */
        if (f->binding->arity != f->code->arity || !f->binding->depths) return false;
        for (uint32_t j = 0; j < f->code->arity; ++j)
            if (f->binding->depths[j]) return false;
    }
    switch (f->kind) {
    case K_BIND: return f->code->op == TM_LET;
    case K_IF: return true;
    case K_ARGUMENT:
        return (f->code->op == TM_CALL || f->code->op == TM_EQUAL) &&
            f->position < f->code->arity && f->next_argument == f->position + 1 &&
            f->code->head && f->arguments && f->arguments[0] &&
            (f->code->head->source->kind == ATOM_EXPR ||
             atom_eq(f->code->head->source, f->arguments[0]));
    case K_CHECK: return f->expected && !atom_has_vars(f->expected);
    case K_COUNT: case K_EMPTY: case K_REFLECT: return true;
    default: return false;
    }
}

static Atom *residual_step(RelayContext *v, TmContinuation *f) {
    TmMachine *m = v->observer;
    Arena *a = &m->arena;
    TmCode *c = f->code;
    v->outside = f->scope;
    switch (f->kind) {
    case K_BIND: {
        TmScope *local = fresh_scope(m, NULL, c->schema, c->bound_names);
        Atom *pattern = local ? syntax(m, local, c->pattern) : NULL;
        Atom *body = pattern ? residual_code(v, c->children[2], local) : NULL;
        return body ? atom_expr3(a, atom_symbol(a, "Bind"), pattern, body) : NULL;
    }
    case K_IF: {
        Atom *yes = residual_code(v, c->children[1], NULL);
        Atom *no = residual_code(v, c->children[2], NULL);
        return yes && no ? atom_expr3(a, atom_symbol(a, "Test"), yes, no) : NULL;
    }
    case K_CHECK: return atom_expr2(a, atom_symbol(a, "Check"), f->expected);
    case K_COUNT: return atom_symbol(a, "Count");
    case K_EMPTY: return atom_symbol(a, "IsEmpty");
    case K_REFLECT: return atom_symbol(a, "Reflect");
    case K_ARGUMENT: {
        Atom **items = work(m, c->arity * sizeof *items);
        if (!items) return NULL;
        for (uint32_t j = 0; j < c->arity; ++j) {
            if (j == f->position) continue;
            items[j] = j < f->position ? residual_value(v, f->arguments[j+1]) :
                residual_code(v, c->children[j], NULL);
            if (!items[j]) return NULL;
        }
        Atom *fields[] = {atom_symbol(a, "Apply"), residual_value(v, f->arguments[0]),
            atom_expr(a, items, f->position),
            atom_expr(a, items + f->position + 1, c->arity - f->position - 1)};
        for (size_t j = 0; j < 4; ++j) if (!fields[j]) return NULL;
        return atom_expr(a, fields, 4);
    }
    default: return NULL;
    }
}

/* Name pending stores before rendering any frame: an inner continuation
 * can refer to an outer store. Neither its contents nor its numeric
 * identity are part of the description. */
static bool residual_cells(RelayContext *v, TmContinuation *frames, size_t at) {
    const PrimeNeedSnapshot *heap = bindings_need_view(&v->branch->bindings);
    Arena *a = &v->observer->arena;
    for (TmContinuation *f = frames; f; f = f->next, ++at) {
        if (f->kind != K_MEMO) continue;
        uint64_t id;
        PrimeNeedCellView cell;
        VarId name;
        if (at >= UINT32_MAX || !prime_need_ref_belongs_to(f->expected, heap, &id) ||
            !prime_need_snapshot_lookup(heap, id, &cell) ||
            cell.cache_state != PRIME_NEED_CACHE_EVALUATING || cell.evaluator_id != f->evaluator ||
            cetta_u64_index_insert(&v->cells, id, (uint32_t)at) != CETTA_GSLT_U32_INDEX_INSERTED_V1 ||
            !fresh_var_id_try(&name)) return false;
        Atom *slot = slot_variable(a, 0, name);
        if (!slot || !(v->steps[at] = atom_expr2(a, atom_symbol(a, "Remember"), slot))) return false;
    }
    return true;
}

static Atom *residual_view(TmMachine *parent, TmBranch *b, Atom *term) {
    Arena *a = &parent->arena;
    Atom *test = atom_expr2(a, atom_symbol(a, b->retry_constraints ? "Equations" : "Needs"), term);
    if (!test || b->world || b->provider || b->code) return test;
    TmContinuation *frames = b->continuation;
    if (b->retry_constraints && frames && frames->kind == K_ROUTE && !frames->expected)
        frames = frames->next;
    if (!b->retry_constraints && frames && frames->kind == K_DISPATCH) {
        if (frames->arrows || frames->code->home ||
            !frames->code->head || !atom_eq(frames->call, term)) return test;
        frames = frames->next;
    } else if (!b->retry_constraints) {
        /* A direct value reader keeps its own frame when it waits.
         * The awaited variable is the hole, not a call to perform. */
        if (!frames || !b->value || term->kind != ATOM_VAR || !atom_eq(b->value, term) ||
            (frames->kind != K_IF && frames->kind != K_REFLECT &&
             frames->kind != K_COUNT && frames->kind != K_EMPTY)) return test;
    }
    if (!frames) return test;
    size_t n = b->retry_constraints ? 2 : 1;
    bool memo = false;
    for (TmContinuation *f = frames; f; f = f->next) {
        if (!residual_supported(f)) return test;
        if (f->kind == K_MEMO) memo = true;
        if (++n > SIZE_MAX / sizeof(Atom *)) return NULL;
    }
    Atom **steps = work(parent, n * sizeof *steps);
    if (!steps || !(steps[0] = atom_symbol(a, "Then"))) return NULL;
    RelayContext v = {.observer = parent, .branch = b, .steps = steps};
    size_t at = 1;
    if (b->retry_constraints) {
        Atom *value = residual_value(&v, b->value);
        if (!value || !(steps[at++] = atom_expr2(a, atom_symbol(a, "Yield"), value))) return NULL;
    }
    cetta_u64_index_init(&v.locals);
    cetta_u64_index_init(&v.cells);
    cetta_var_map_init(&v.free_vars);
    if (!memo || residual_cells(&v, frames, at)) {
        for (TmContinuation *f = frames; f; f = f->next) {
            if (f->kind != K_MEMO && !(steps[at] = residual_step(&v, f))) break;
            ++at;
        }
    }
    cetta_u64_index_free(&v.cells);
    cetta_u64_index_free(&v.locals);
    cetta_var_map_free(&v.free_vars);
    Atom **env = at == n && v.count < SIZE_MAX / sizeof *env ?
        work(parent, (v.count + 1) * sizeof *env) : NULL;
    if (env && v.count) memcpy(env + 1, v.env, v.count * sizeof *env);
    free(v.env);
    if (!env || !(env[0] = atom_symbol(a, "Given"))) return NULL;
    Atom *fields[] = {atom_symbol(a, "Residual"), test,
        atom_expr(a, steps, n), atom_expr(a, env, v.count + 1)};
    if (!fields[0] || !fields[2] || !fields[3]) return NULL;
    Atom *whole = atom_expr(a, fields, 4);
    if (!whole) return NULL;
    if (!relay_data(whole)) return atom_symbol(a, "Protected");
    return atom_deep_copy_single(a, whole);
}
