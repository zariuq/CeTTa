static bool relay_nonlocal(const Atom *term, void *unused) {
    (void)unused;
    if (term->kind == ATOM_VAR)
        return !cetta_frame_identity_is_none(term->var_id.epoch);
    if (term->kind != ATOM_EXPR || !term->expr.len) return false;
    Atom *head = term->expr.elems[0];
    return tm_named(head, "ctx") || tm_named(head, "capture") || tm_named(head, "ABTBind");
}

/* A lexical match on closed data only needs a local substitution.
 * Solve with the same scope-aware matcher. Do not copy the growing
 * caller environment into the next branch, or expose local bindings
 * as pending logical constraints. A contextual, unresolved or shared
 * pattern stays with the ordinary solver.
 *
 * Return 2 for the general route, 1 for a projected scope, 0 for a
 * definite mismatch and -1 for a resource failure. */
static int relay_ground_scope(TmMachine *m, TmBranch *b, TmScope *parent,
        BindingsFrameSchema *schema, const VarId *keys, Atom *pattern, Atom *datum,
        TmScope **out) {
    if (!m->query.relay || m->answer_use == TM_WITH_BINDINGS || m->exports || m->transaction ||
        b->collector != &m->root || b->retry_constraints || b->bindings.prime_ext ||
        b->bindings.eq_len || m->program->mixed.in_term_binders ||
        !datum || atom_has_vars(datum)) return 2;
    uint32_t count = bindings_frame_schema_len(schema);
    bool complete = false;
    if (!count || atom_graph_any_checked(pattern, relay_nonlocal, NULL, NULL, SIZE_MAX, &complete) ||
        !complete) return 2;
    Bindings local;
    bindings_init(&local);
    TmScope *scope = open_scope_named(m, parent, schema, &local, keys);
    Atom *opened = scope ? syntax(m, scope, pattern) : NULL;
    int result = opened ? match_data(m, &local, opened, datum) : -1;
    if (result == 1) {
        for (uint32_t j = 0; j < count; ++j) {
            BindingValue v = bindings_lookup_value_id(&local, scope->slots[j]->var_id);
            if (!v.skeleton || binding_value_is_contextual(v) || atom_has_vars(v.skeleton) ||
                registry_lookup_ref(m->registry, v.skeleton) || tm_named(v.skeleton, "&self")) {
                result = 2;
                break;
            }
            scope->slots[j] = v.skeleton;
        }
    }
    bindings_free(&local);
    if (result == 1) *out = scope;
    return result;
}
