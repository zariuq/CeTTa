/* Portable cuts of isolated searches. Reify a closed instruction or a
 * pending value and its stack, not a cursor into the original query.
 * Text of a library's module means more than its words: decline it.
 * A cut is untrusted data on re-entry. Never accept native handles,
 * a selected overload, a caller's world, or a suspended effect here. */
typedef struct {
    TmBranch *branch;
    TmScope *scope;
} CutScope;

static bool relay_static_head(const Atom *term, void *unused) {
    (void)unused;
    return term->kind == ATOM_EXPR && term->expr.len && term->expr.elems[0]->kind == ATOM_VAR;
}

static Atom *relay_capture_leaf(Arena *a, Atom *var, void *raw) {
    CutScope *scope = raw;
    Atom *name = scope_variable(a, var, scope->scope);
    Atom *v = name ? bindings_apply_graph(&scope->branch->bindings, a, name) : NULL;
    if (!v || !relay_scalar(v)) return NULL;
    /* A value must not become a fresh reference lookup or a binder
     * when it is inserted in the new program. */
    if (v->kind == ATOM_SYMBOL && (atom_name_cstr(v)[0] == '&' || atom_name_cstr(v)[0] == '?'))
        return NULL;
    return atom_deep_copy_single(a, v);
}

static Atom *relay_close_plan(Arena *a, TmBranch *b, TmCode *plan, TmScope *scope) {
    Atom *term = plan->source;
    if (plan->home || !relay_data(term)) return NULL;
    if (!atom_has_vars(term)) return atom_deep_copy(a, term);
    bool complete = false;
    if (plan->lexical || plan->contextual ||
        atom_graph_any_checked(term, relay_static_head, NULL, NULL, SIZE_MAX, &complete) || !complete)
        return NULL;
    Atom *closed = cetta_atom_rewrite_vars(a, term, relay_capture_leaf, &(CutScope){b, scope}, false);
    return closed && !atom_has_vars(closed) && relay_data(closed) ? closed : NULL;
}

static bool relay_plain_application(TmMachine *m, TmCode *code) {
    if (!code || (code->op != TM_CALL && code->op != TM_EQUAL) ||
        !code->head || !code->arity || code->home) return false;
    Atom *head = code->head->source;
    if (head->kind != ATOM_SYMBOL || tm_declaration(m->program, head) ||
        abt_signature_lookup(&m->program->binders, atom_symbol_current_id(head), code->arity)) return false;
    for (TmStrategy *p = m->program->strategies; p; p = p->next)
        if (p->head == atom_symbol_current_id(head)) return false;
    return true;
}

static Atom *relay_cut_frame(TmMachine *m, Arena *a, TmBranch *b, TmContinuation *f) {
    if (f->kind == K_IF) {
        Atom *yes = relay_close_plan(a, b, f->code->children[1], f->scope);
        Atom *no = relay_close_plan(a, b, f->code->children[2], f->scope);
        return yes && no ? atom_expr3(a, atom_symbol(a, "Test"), yes, no) : NULL;
    }
    if (!relay_plain_application(m, f->code) || f->arrows || f->strategy || f->binding)
        return NULL;
    if (f->kind == K_DISPATCH) {
        if (f != b->continuation || b->code || !relay_data(f->call) || atom_has_vars(f->call))
            return NULL;
        return atom_symbol(a, "Dispatch");
    }
    if (f->kind != K_ARGUMENT || f->next_argument != f->position + 1) return NULL;
    CettaExprLen count = (CettaExprLen)f->code->arity + 1;
    Atom **xs = arena_alloc(a, count * sizeof *xs);
    if (!xs) return NULL;
    for (uint32_t j = 0; j <= f->position; ++j) {
        Atom *v = f->arguments[j];
        if (!relay_data(v) || atom_has_vars(v) || !(xs[j] = atom_deep_copy(a, v))) return NULL;
    }
    if (!atom_eq(xs[0], f->code->head->source)) return NULL;
    xs[f->position + 1] = atom_unit(a);
    if (!xs[f->position + 1]) return NULL;
    for (uint32_t j = f->position + 1; j < f->code->arity; ++j) {
        xs[j + 1] = relay_close_plan(a, b, f->code->children[j], f->scope);
        if (!xs[j + 1]) return NULL;
    }
    Atom *call = atom_expr(a, xs, count);
    return call ? atom_expr3(a, atom_symbol(a, "Argument"), atom_int(a, f->position), call) : NULL;
}

static Atom *relay_cut_task(TmMachine *m, Arena *a, TmBranch *b) {
    if (b->collector != &m->root || b->provider || b->step || b->producer || b->census || b->delay || b->residual ||
        b->retry_constraints || b->world || b->bindings.prime_ext || b->bindings.eq_len)
        return NULL;
    size_t count = 2;
    for (TmContinuation *f = b->continuation; f; f = f->next) ++count;
    if (count > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **xs = arena_alloc(a, count * sizeof *xs);
    if (!xs) return NULL;
    xs[0] = atom_symbol(a, b->code ? "Enter" : "Yield");
    if (b->code) xs[1] = relay_close_plan(a, b, b->code, b->scope);
    else if (!b->value || atom_has_vars(b->value) || !relay_data(b->value)) return NULL;
    else xs[1] = atom_deep_copy(a, b->value);
    if (!xs[0] || !xs[1]) return NULL;
    size_t entry = 2;
    for (TmContinuation *f = b->continuation; f; f = f->next) {
        xs[entry] = relay_cut_frame(m, a, b, f);
        if (!xs[entry++]) return NULL;
    }
    return atom_expr(a, xs, count);
}

static Atom *relay_freeze(TmMachine *parent, RelayWork *w) {
    Arena *a = &parent->arena;
    TmMachine *m = &w->machine;
    RelayModule *module = w->isolated ?
        cetta_native_handle_get_owned(parent->context, relay_module_kind, w->module) : NULL;
    if (!module || !m->read_only || m->suspended || m->error || m->output.len ||
        !m->pending || m->space != m->home || !space_read_token_matches_live_space(m->checkpoint, m->home))
        return atom_symbol(a, "protected");
    Atom *bytes = relay_source(parent->context, a, true, atom_symbol(a, "atoms"), module->source);
    if (!bytes || bytes->kind != ATOM_GROUNDED || bytes->ground.gkind != GV_STRING)
        return atom_symbol(a, "protected");
    if (!expose_selections(m)) return NULL;
    size_t n = 0;
    for (TmBranch *b = m->pending; b; b = b->next) ++n;
    if (n > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **tasks = work(parent, n * sizeof *tasks);
    if (!tasks) return NULL;
    n = 0;
    for (TmBranch *b = m->pending; b; b = b->next) {
        tasks[n] = relay_cut_task(m, a, b);
        if (!tasks[n++]) return atom_symbol(a, "protected");
    }
    Atom *cells[] = {atom_symbol(a, "Residual"), atom_int(a, 1), bytes,
                     atom_symbol(a, m->fifo ? "fifo" : "dfs"), atom_expr(a, tasks, n)};
    for (unsigned i = 0; i < 5; ++i) if (!cells[i]) return NULL;
    return atom_expr(a, cells, 5);
}

static TmCode *relay_reload_code(TmMachine *m, Atom *term) {
    Atom *own = atom_deep_copy_single(&m->query.arena, term);
    if (!own || !abt_scope_check(&m->program->binders, 0, own)) return NULL;
    return tm_compile(&m->query, own);
}

static bool relay_reload_frame(TmMachine *m, TmBranch *b, Atom *frame, bool inner) {
    if (tm_named(frame, "Dispatch")) {
        if (!inner || b->code || !b->value) return false;
        TmCode *call = relay_reload_code(m, b->value);
        if (!relay_plain_application(m, call)) return false;
        TmContinuation *f = continuation(m, b, K_DISPATCH, call);
        if (!f) return false;
        f->call = b->value;
        b->continuation = f;
        return true;
    }
    if (frame->kind != ATOM_EXPR || frame->expr.len != 3) return false;
    Atom **xs = frame->expr.elems;
    if (tm_named(xs[0], "Test")) {
        Atom *parts[] = {atom_symbol(&m->arena, "if"), atom_unit(&m->arena), xs[1], xs[2]};
        Atom *conditional = parts[0] && parts[1] ? atom_expr(&m->arena, parts, 4) : NULL;
        TmCode *if_code = conditional ? relay_reload_code(m, conditional) : NULL;
        if (!if_code || if_code->op != TM_IF) return false;
        b->continuation = continuation(m, b, K_IF, if_code);
        return b->continuation != NULL;
    }
    if (!tm_named(xs[0], "Argument") || !relay_natural(xs[1])) return false;
    TmCode *call = relay_reload_code(m, xs[2]);
    if (!relay_plain_application(m, call) || xs[1]->ground.ival >= call->arity) return false;
    uint32_t i = (uint32_t)xs[1]->ground.ival;
    Atom *hole = call->children[i]->source;
    if (hole->kind != ATOM_EXPR || hole->expr.len) return false;
    TmContinuation *f = continuation(m, b, K_ARGUMENT, call);
    if (!f) return false;
    f->position = i;
    f->next_argument = i + 1;
    f->arguments = call->source->expr.elems;
    b->continuation = f;
    return true;
}

static bool relay_reload_task(TmMachine *m, TmBranch *b, Atom *task) {
    if (task->kind != ATOM_EXPR || task->expr.len < 2) return false;
    Atom **xs = task->expr.elems;
    b->continuation = NULL;
    b->code = NULL;
    b->value = NULL;
    if (tm_named(xs[0], "Enter")) {
        b->code = relay_reload_code(m, xs[1]);
        if (!b->code) return false;
    } else if (tm_named(xs[0], "Yield")) {
        if (!abt_scope_check(&m->program->binders, 0, xs[1])) return false;
        b->value = atom_deep_copy_single(&m->query.arena, xs[1]);
        if (!b->value) return false;
    } else return false;
    for (CettaExprLen j = task->expr.len; j > 2; --j)
        if (!relay_reload_frame(m, b, xs[j - 1], j == 3)) return false;
    return true;
}

static Atom *relay_restore(TmMachine *parent, Atom *saved) {
    Arena *a = &parent->arena;
    Atom *bad = atom_symbol(a, "invalid-residual");
    if (!relay_tagged(saved, "Residual") || saved->expr.len != 5 ||
        !relay_data(saved) || atom_has_vars(saved)) return bad;
    Atom **xs = saved->expr.elems;
    if (!relay_natural(xs[1]) || xs[1]->ground.ival != 1 ||
        (!tm_named(xs[3], "fifo") && !tm_named(xs[3], "dfs")) ||
        xs[4]->kind != ATOM_EXPR || !xs[4]->expr.len) return bad;
    Atom *format = atom_symbol(a, "atoms");
    Atom *doc = relay_source(parent->context, a, false, format, xs[2]);
    if (!doc) return NULL;
    if (!relay_tagged(doc, "Source")) return bad;
    Atom *text = relay_source(parent->context, a, true, format, doc);
    if (!text || !atom_eq(text, xs[2])) return bad;
    Atom *module = relay_install(parent, doc);
    if (!module) return NULL;
    if (!cetta_native_handle_get_owned(parent->context, relay_module_kind, module)) return bad;
    Atom *h = relay_work_new(parent, atom_unit(a), false, module);
    if (!h) return NULL;
    RelayOwner *owner = cetta_native_handle_get_owned(parent->context, relay_work_kind, h);
    if (!owner || !owner->work) return bad;
    TmMachine *m = &owner->work->machine;
    if (!m->pending || m->error) return bad;
    m->fifo = tm_named(xs[3], "fifo");
    for (CettaExprIndex i = 0; i < xs[4]->expr.len; ++i) {
        TmBranch *b = i ? clone_branch(m, m->pending) : m->pending;
        if (!b) return NULL;
        if (i) {
            m->pending_tail->next = b;
            m->pending_tail = b;
        }
        if (!relay_reload_task(m, b, xs[4]->expr.elems[i])) return bad;
    }
    return h;
}
