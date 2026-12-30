/* Reflect the active ABT signature, not a second binder table.
 * Every field is carried by the same contextual abstraction that
 * higher-order matching produces. No loose index crosses a call. */
static Atom *relay_peel_cut(Atom *cut, uint64_t *arity) {
    if (!relay_tagged(cut, "Contextual") || cut->expr.len != 3 ||
        !relay_word(cut->expr.elems[1]) || cut->expr.elems[1]->ground.ival < 0)
        return NULL;
    *arity = (uint64_t)cut->expr.elems[1]->ground.ival;
    Atom *body = cut->expr.elems[2];
    for (uint64_t i = 0; i < *arity; ++i) {
        if (!relay_tagged(body, "lam") || body->expr.len != 2) return NULL;
        body = body->expr.elems[1];
    }
    return body;
}

static Atom *relay_wrap_cut(TmMachine *m, Atom *term, uint64_t width) {
    Arena *a = &m->arena;
    Atom *lam = atom_symbol(a, "lam"), *tag = atom_symbol(a, "Contextual");
    Atom *n = width <= INT64_MAX ? atom_int(a, (int64_t)width) : NULL;
    if (!term || !lam || !tag || !n) return NULL;
    for (uint64_t i = 0; i < width; ++i)
        if (!cetta_eval_episode_step(&m->episode, 1) || !(term = atom_expr2(a, lam, term)))
            return NULL;
    return atom_expr3(a, tag, n, term);
}

static const AbtSignatureEntry *relay_depths(TmMachine *m, Atom *head, CettaExprLen count) {
    return head->kind == ATOM_SYMBOL && cetta_expr_len_fits_u32(count) ?
        abt_signature_lookup(&m->program->binders, atom_symbol_current_id(head), (uint32_t)count) : NULL;
}

static Atom *relay_show_cut(TmMachine *m, Atom *body, uint64_t width) {
    Arena *a = &m->arena;
    uint64_t index;
    if (object_index(body, &index))
        return atom_expr2(a, atom_symbol(a, "Bound"), body->expr.elems[1]);
    if (body->kind != ATOM_EXPR || !body->expr.len)
        return atom_expr2(a, atom_symbol(a, "Leaf"), body);
    CettaExprLen n = body->expr.len;
    if (n > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **xs = work(m, n * sizeof *xs);
    if (!xs) return NULL;
    const AbtSignatureEntry *e = relay_depths(m, body->expr.elems[0], n - 1);
    for (CettaExprIndex i = 0; i < n; ++i) {
        uint64_t k = i && e ? e->depths[i-1] : 0;
        xs[i] = relay_wrap_cut(m, body->expr.elems[i], width + k);
        if (!xs[i]) return NULL;
    }
    Atom *fields = atom_expr(a, xs, n);
    return fields ? atom_expr2(a, atom_symbol(a, "Children"), fields) : NULL;
}

static Atom *relay_make_cut(TmMachine *m, Atom *shape, uint64_t width) {
    Arena *a = &m->arena;
    Atom *invalid = atom_symbol(a, "InvalidScope");
    if (shape->kind != ATOM_EXPR || shape->expr.len != 2) return invalid;
    Atom *data = shape->expr.elems[1], *body;
    if (relay_tagged(shape, "Bound")) {
        if (!relay_word(data) || data->ground.ival < 0 || (uint64_t)data->ground.ival >= width)
            return invalid;
        Atom *idx = atom_symbol(a, "idx");
        if (!idx || !(body = atom_expr2(a, idx, data))) return NULL;
    } else if (relay_tagged(shape, "Leaf")) {
        if (data->kind == ATOM_EXPR && data->expr.len) return invalid;
        body = data;
    } else if (relay_tagged(shape, "Children")) {
        if (data->kind != ATOM_EXPR || !data->expr.len) return invalid;
        CettaExprLen n = data->expr.len;
        if (n > SIZE_MAX / sizeof(Atom *) || !cetta_expr_len_fits_u32(n - 1)) return invalid;
        Atom **xs = work(m, n * sizeof *xs);
        if (!xs) return NULL;
        const AbtSignatureEntry *e = NULL;
        for (CettaExprIndex i = 0; i < n; ++i) {
            uint64_t arity;
            xs[i] = relay_peel_cut(data->expr.elems[i], &arity);
            if (!xs[i] || arity != width + (i && e ? e->depths[i-1] : 0)) return invalid;
            if (!i) {
                if (tm_named(xs[0], "idx")) return invalid;
                e = relay_depths(m, xs[0], n - 1);
            }
        }
        body = atom_expr(a, xs, n);
        if (!body) return NULL;
    } else return invalid;
    if (!abt_scope_check(&m->program->binders, width, body)) return invalid;
    return relay_wrap_cut(m, body, width);
}

/* Close free logical variables in order of first occurrence. Wrapping
 * each newly bound variable before closing the next preserves the
 * indices of inner object binders. This is data, never a closure over
 * a registry or over authority. */
static Atom *relay_generalize(TmMachine *m, const AbtSignature *sig, Atom *term) {
    Arena *a = &m->arena;
    if (!abt_scope_check(sig, 0, term)) return atom_symbol(a, "InvalidScope");
    CettaVarMap names;
    cetta_var_map_init(&names);
    Atom *body = cetta_atom_rewrite_vars(a, term, wait_variable, &names, true);
    Atom *lam = atom_symbol(a, "lam");
    uint32_t count = names.len;
    for (uint32_t j = count; body && lam && j; --j) {
        if (!cetta_eval_episode_step(&m->episode, 1)) { body = NULL; break; }
        body = abt_close(sig, a, names.items[j-1].mapped_var, body);
        if (body) body = atom_expr2(a, lam, body);
    }
    cetta_var_map_free(&names);
    if (!body || !lam) return NULL;
    return atom_expr3(a, atom_symbol(a, "Contextual"), atom_int(a, count), body);
}

/* Read one generated record without installing a module or granting
 * authority. The caller supplies the signature that owns the binders. */
static Atom *relay_read_record(TmMachine *m, const AbtSignature *sig, Atom *row) {
    Atom *error = NULL;
    Atom *term = relay_scope(sig, &m->arena, row, &error);
    return term ? relay_generalize(m, sig, term) : error;
}

static Atom *relay_reopen(TmMachine *m, TmBranch *b, Atom *cut) {
    Arena *a = &m->arena;
    uint64_t count;
    Atom *body = relay_peel_cut(cut, &count);
    const AbtSignature *sig = &m->program->binders;
    if (!body || count > UINT32_MAX || atom_has_vars(body) || !abt_scope_check(sig, count, body))
        return atom_symbol(a, "InvalidScope");
    if (!count) return body;
    if (!cetta_eval_episode_step(&m->episode, count)) return NULL;
    BindingsFrameSchema *schema = tm_slot_schema(tm_world(m), (uint32_t)count);
    TmScope *scope = schema ? open_scope(m, NULL, schema, &b->bindings) : NULL;
    return scope ? abt_subst_vars(sig, a, scope->slots, count, body) : NULL;
}

static bool relay_cut_call(TmMachine *m, TmBranch *b, Atom *call, bool *handled) {
    Atom **xs = call->expr.elems;
    bool show = call->expr.len == 2 && tm_named(xs[0], "scope:view");
    bool make = call->expr.len == 3 && tm_named(xs[0], "scope:make");
    bool read = call->expr.len == 2 && tm_named(xs[0], "scope:read");
    bool generalize = call->expr.len == 2 && tm_named(xs[0], "scope:generalize");
    bool fresh = call->expr.len == 2 && tm_named(xs[0], "scope:fresh");
    if (!show && !make && !read && !generalize && !fresh) return true;
    *handled = true;
    uint64_t width = 0;
    Atom *body = relay_peel_cut(xs[1], &width);
    Atom *result;
    if (m->program->mixed.in_term_binders)
        result = atom_symbol(&m->arena, "NamedContext");
    else if (!relay_data(call)) result = atom_symbol(&m->arena, "InvalidScope");
    else if (read) result = relay_read_record(m, &m->program->binders, xs[1]);
    else if (generalize) result = relay_generalize(m, &m->program->binders, xs[1]);
    else if (fresh) result = relay_reopen(m, b, xs[1]);
    else if (!body || !abt_scope_check(&m->program->binders, width, body))
        result = atom_symbol(&m->arena, "InvalidScope");
    else result = show ? relay_show_cut(m, body, width) : relay_make_cut(m, xs[2], width);
    if (!result) return m->episode.completion != CETTA_EVAL_COMPLETE;
    b->code = NULL;
    b->value = result;
    return true;
}
