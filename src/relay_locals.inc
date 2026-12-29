static bool relay_contextual(const Atom *term, void *unused) {
    (void)unused;
    return term->kind == ATOM_EXPR && term->expr.len >= 2 && tm_named(term->expr.elems[0], "ctx");
}

/* A contextual application stands for other terms: only the ordinary
 * solver can match a value that holds one. */
static bool relay_plain(TmMachine *m, const Atom *term) {
    if (!atom_may_be_contextual(term)) return true;
    TmSyntaxFacts *facts = syntax_facts(m, term);
    if (facts && facts->plain) return true;
    bool complete = false;
    if (atom_graph_any_checked(term, relay_contextual, NULL, NULL, SIZE_MAX, &complete) || !complete)
        return false;
    if (facts) facts->plain = true;
    return true;
}

/* Match a pattern against a value and write each of its names into its slot.
 * Nothing is bound: a variable of the value stays open in what a name
 * receives, and the solver takes over (2) where the match depends on what
 * such a variable stands for. Terms that clash (0) clash for any values.
 * The value is well scoped, so only a part of it under one of its binders
 * can hold an outer index. */
static int relay_match_slots(TmMachine *m, TmScope *scope, Atom *pattern, Atom *datum) {
    TmPairs pairs = {0};
    bool open = false;
    int result = push_pair(&pairs, (TmPair){.left = pattern, .right = datum}) ? 1 : -1;
    while (result == 1 && pairs.len) {
        TmPair pair = pairs.items[--pairs.len];
        Atom *left = pair.left, *right = pair.right;
        if (!pair.opened && left->kind == ATOM_VAR) {
            Atom **slot = scope_slot(scope, left->var_id);
            if (slot && !*slot) {
                *slot = right;
                if (pair.depth && !match_closed(m, right)) result = tm_capacity_failed() ? -1 : 0;
                continue;
            }
            if (slot) left = *slot;
            pair.opened = true;
        }
        bool closed = !atom_has_vars(left);
        if ((pair.opened || closed) && atom_eq(left, right)) continue;
        if (closed && !atom_has_vars(right)) {
            result = 0;
            break;
        }
        if (left->kind == ATOM_VAR || right->kind == ATOM_VAR) {
            open = true;
            continue;
        }
        if (left->kind != ATOM_EXPR || right->kind != ATOM_EXPR || left->expr.len != right->expr.len) {
            result = 0;
            break;
        }
        const AbtSignatureEntry *entry = atom_may_mention_binder(right) && right->expr.len &&
            right->expr.elems[0]->kind == ATOM_SYMBOL ?
            abt_signature_lookup(&m->program->binders, atom_symbol_current_id(right->expr.elems[0]),
                                 (uint32_t)(right->expr.len - 1)) : NULL;
        for (CettaExprIndex i = 0; result == 1 && i < left->expr.len; ++i)
            if (!push_pair(&pairs, (TmPair){.left = left->expr.elems[i], .right = right->expr.elems[i],
                    .depth = pair.depth + (entry && i ? entry->depths[i - 1] : 0),
                    .opened = pair.opened})) result = -1;
    }
    if (pairs.items != pairs.local) free(pairs.items);
    return result == 1 && open ? 2 : result;
}

/* A lexical match needs no more than a local substitution, unless it has to
 * decide a variable of the value. Do not copy the growing caller environment
 * into the next branch, or expose local bindings as pending logical
 * constraints. A contextual, unresolved or shared pattern stays with the
 * ordinary solver.
 *
 * The value is read once, however many patterns it is matched with. Return 1
 * with its current form in *DATUM, 2 where only the ordinary solver applies,
 * 0 where it has no reading and -1 for a resource failure. */
static int relay_local_value(TmMachine *m, TmBranch *b, Atom **datum) {
    if (!m->query.relay || m->answer_use == TM_WITH_BINDINGS || m->exports || m->transaction ||
        b->retry_constraints || b->bindings.prime_ext ||
        b->bindings.eq_len || m->program->mixed.in_term_binders || !*datum) return 2;
    /* A collector publishes substitutions visible to its caller. A
     * lexical pattern against a closed exact value can assign only its
     * own slots, so there is no such substitution. Keep every other
     * kind of nested match with the solver, including syntax awaiting
     * binder resolution and handles whose printed id is an integer. */
    if (b->collector != &m->root) {
        uint32_t facts = (*datum)->structural_facts;
        if (!(facts & ATOM_STRUCTURAL_FACTS_VALID) || !(facts & ATOM_STRUCTURAL_EXACT) ||
            (facts & (ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID | ATOM_STRUCTURAL_HAS_RATIONAL)) ||
            atom_may_mention_binder(*datum) || atom_may_be_contextual(*datum)) return 2;
    }
    Atom *read = match_syntax(m, *datum);
    if (!read) return tm_capacity_failed() ? -1 : 0;
    int status = 1;
    read = contextual_normalize(m, &b->bindings, read, &status);
    if (!read) return status;
    if (!relay_plain(m, read)) return 2;
    *datum = read;
    return 1;
}

/* The pattern of a let or a case arm, or NULL where the solver must read it.
 * An equation's pattern was read when its program was compiled. */
static Atom *relay_local_pattern(TmMachine *m, const TmCode *binder) {
    return binder->local ? match_syntax(m, binder->pattern) : NULL;
}

/* Match PATTERN with a value that relay_local_value has read with result
 * VALUE. Return 2 for the general route, 1 for a projected scope, 0 for a
 * definite mismatch and -1 for a resource failure. */
static int relay_local_scope(TmMachine *m, int value, TmScope *parent,
        BindingsFrameSchema *schema, const VarId *keys, Atom *pattern, Atom *datum,
        TmScope **out) {
    if (value < 0) return value;
    if (!pattern || value == 2) return 2;
    if (!value) return 0;
    uint32_t count = bindings_frame_schema_len(schema);
    TmScope *scope = parent ? parent : &m->empty_scope;
    if (!count) {
        int result = relay_match_slots(m, scope, pattern, datum);
        if (result == 1) *out = scope;
        return result;
    }

    /* A failed candidate owns no lexical scope. In particular a tuple
     * used as a call can meet many equations before one matches. Retain
     * the schema and slots only for the branch that will read them. */
    Atom *local[16] = {0};
    Atom **slots = count <= sizeof local / sizeof *local ? local : calloc(count, sizeof *slots);
    if (!slots) return -1;
    TmScope trial = {.schema = schema, .parent = parent, .keys = keys, .slots = slots};
    int result = relay_match_slots(m, &trial, pattern, datum);
    for (uint32_t i = 0; result == 1 && i < count; ++i)
        if (!slots[i] || registry_lookup_ref(m->registry, slots[i]) || tm_named(slots[i], "&self"))
            result = 2;
    if (result == 1) {
        Atom **kept = work(m, (size_t)count * sizeof *kept);
        if (kept) memcpy(kept, slots, (size_t)count * sizeof *kept);
        scope = kept ? scope_view(m, parent, schema, keys, kept) : NULL;
        if (scope) *out = scope;
        else result = -1;
    }
    if (slots != local) free(slots);
    return result;
}
