/* A closed call can finish with an open result. Keep the template, never
 * the caller's bindings. Specialization.RecordedReuse supplies the path
 * condition and FreshResultReuse the delivery law. Nothing here drives a
 * producer: a miss continues with ordinary equation selection. */

enum {
    PETTA_TEMPLATE_FAMILY = 16,
    PETTA_TEMPLATE_PROOFS = 32,
    PETTA_TEMPLATE_SETS = 128,
    PETTA_TEMPLATE_WAYS = 4,
    PETTA_TEMPLATE_NODES = 512,
    PETTA_TEMPLATE_DEPTH = 48,
    PETTA_TEMPLATE_STORAGE = 1024 * 1024,
};

typedef struct {
    SymbolId head;
    CettaExprLen arity;
} PettaTemplateHead;

typedef struct {
    PettaTemplateHead heads[PETTA_TEMPLATE_FAMILY];
    unsigned count, remaining;
} PettaTemplateFamily;

typedef struct {
    PettaTemplateHead key;
    bool admitted;
} PettaTemplateProof;

typedef struct {
    Atom *call, *value;
    uint32_t hash;
    bool seen;
} PettaResultLine;

typedef struct {
    PettaResultLine lines[PETTA_TEMPLATE_WAYS];
    unsigned next;
} PettaResultSet;

typedef struct PettaResultTemplates {
    SpaceTheoryToken program;
    uint64_t program_epoch;
    PettaMachineAuthorityToken authority;
    PettaTemplateProof proofs[PETTA_TEMPLATE_PROOFS];
    PettaResultSet sets[PETTA_TEMPLATE_SETS];
    Arena storage;
    bool initialized;
    bool observer_checked;
    bool order_exposed;
    uint64_t observer_epoch;

    /* Only the current observation has a destination. Its identity
     * survives heap movement. All saved atoms belong to storage. */
    PettaResultLine *pending;
    size_t height, choices;
    VarId destination;
    unsigned steps;
} PettaResultTemplates;

static bool petta_result_templates_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *ref = getenv("CETTA_PETTA_RESULT_TEMPLATE_REFERENCE");
        enabled = !ref || !*ref || strcmp(ref, "0") == 0;
    }
    return enabled;
}

static void petta_result_templates_free(PettaResultTemplates *templates) {
    if (!templates) return;
    if (templates->initialized) arena_free(&templates->storage);
    free(templates);
}

/* Bound both tree depth and expanded volume. No carrier, interpreted
 * handle or foreign payload can enter the detached store. */
static bool petta_result_leaf(const Atom *a, bool locals) {
    if (a->kind == ATOM_VAR)
        return locals && !a->name_key;
    if (a->kind == ATOM_SYMBOL)
        return true;
    return a->kind == ATOM_GROUNDED &&
        (a->ground.gkind == GV_INT || a->ground.gkind == GV_BOOL);
}

static bool petta_result_primitive(SymbolId head, CettaExprLen arity) {
    if (arity == 1u)
        return head == g_builtin_syms.car_atom || head == g_builtin_syms.cdr_atom ||
               head == g_builtin_syms.get_metatype || head == g_builtin_syms.size_atom;
    if (arity == 2u)
        return head == g_builtin_syms.cons_atom || head == g_builtin_syms.op_eq ||
               head == g_builtin_syms.case_text || head == g_builtin_syms.let_star;
    if (arity == 3u)
        return head == g_builtin_syms.if_text || head == g_builtin_syms.let;
    return false;
}

/* A standard term comparison can put locals from different firings in
 * one order. Relative slots within a template do not establish that order
 * against variables in its caller. Keep the ordinary execution if the
 * source or the visible program mentions one of these observers. */
static bool petta_result_observer_head(SymbolId h, CettaExprLen n) {
    return petta_result_primitive(h, n) || h == g_builtin_syms.match ||
        petta_semantics_form(h) == PETTA_FORM_APPEND ||
        h == g_builtin_syms.empty_form || h == g_builtin_syms.once ||
        h == g_builtin_syms.collapse || h == g_builtin_syms.superpose ||
        h == g_builtin_syms.add_atom || h == g_builtin_syms.remove_atom ||
        h == g_builtin_syms.println_bang || h == g_builtin_syms.quote ||
        h == g_builtin_syms.op_gt || h == g_builtin_syms.op_lt ||
        h == g_builtin_syms.op_le || h == g_builtin_syms.op_ge ||
        h == g_builtin_syms.op_plus || h == g_builtin_syms.op_minus ||
        h == g_builtin_syms.op_mul || h == g_builtin_syms.equals ||
        h == g_builtin_syms.colon || h == g_builtin_syms.arrow;
}

static bool petta_result_order_free(const Atom *a, unsigned depth, unsigned *room) {
    if (!a || !depth || !*room) return false;
    --*room;
    if (a->kind == ATOM_SYMBOL) {
        SymbolId name = atom_symbol_current_id(a);
        return name != g_builtin_syms.petta_msort && name != g_builtin_syms.sort_atom &&
               name != g_builtin_syms.petta_sort && !grounded_op_is_term_order(name) &&
               name != g_builtin_syms.readln_bang && petta_semantics_form(name) != PETTA_FORM_SREAD;
    }
    if (a->kind == ATOM_EXPR) {
        SymbolId h = atom_head_symbol_id(a);
        /* A reader, evaluator or extension can manufacture an operation
         * absent from the source vocabulary. Require a known surrounding
         * operation even though it is outside the saved call itself. */
        if (h != SYMBOL_ID_NONE && !petta_result_observer_head(h, a->expr.len - 1u) &&
            (petta_program_head_is_intrinsic(h) ||
             (petta_semantics_registered_builtin(h) && petta_program_language_has_word(h))))
            return false;
        for (CettaExprIndex i = 0u; i < a->expr.len; ++i)
            if (!petta_result_order_free(a->expr.elems[i], depth - 1u, room))
                return false;
    }
    return true;
}

static bool petta_result_observer_program(PettaMachineImpl *m) {
    unsigned room = 32768u;
    if (!petta_result_order_free(m->query, PETTA_TEMPLATE_DEPTH, &room)) return false;
    CETTA_SCOPED_SPACE_DEFINITIONS(program, m->space);
    if (space_length64(m->space) > room) return false;
    SpaceEquationCursor cursor;
    if (!space_rule_cursor_init(m->space, SYMBOL_ID_NONE,
            CETTA_RULE_SYNTAX_ORDINARY | m->host.admitted_rule_forms, &cursor))
        return false;
    for (;;) {
        SpaceEquationOccurrence row;
        SpaceEquationCursorStep step = space_rule_cursor_read(&cursor, &row);
        if (step == SPACE_EQUATION_CURSOR_END) return true;
        if (step != SPACE_EQUATION_CURSOR_ITEM ||
            !petta_result_order_free(row.rhs, PETTA_TEMPLATE_DEPTH, &room))
            return false;
    }
}

/* A receiver can supply an operator as data, outside the query's
 * syntax. Check the symbol inventory shared by the native Spaces.
 * Absence is useful only for the current publication epoch. */
static bool petta_result_observer_admits(PettaMachineImpl *m, PettaResultTemplates *t) {
    uint64_t epoch = space_global_mutation_epoch();
    if (t->observer_checked && t->observer_epoch == epoch)
        return true;
    if (!t->observer_checked && !petta_result_observer_program(m))
        return false;
    const TermUniverse *universe = m->space->native.universe;
    if (!universe) return false;
    const SymbolId operations[] = {
        g_builtin_syms.petta_msort, g_builtin_syms.sort_atom, g_builtin_syms.petta_sort,
        g_builtin_syms.term_lt, g_builtin_syms.term_gt,
        g_builtin_syms.term_le, g_builtin_syms.term_ge,
        g_builtin_syms.readln_bang, symbol_lookup_cstr(g_symbols, "sread"),
    };
    for (size_t i = 0u; i < sizeof(operations) / sizeof(*operations); ++i) {
        if (operations[i] == SYMBOL_ID_NONE) continue;
        Atom *symbol = atom_symbol_id(&m->heap, operations[i]);
        if (!symbol || term_universe_lookup_atom_id(universe, symbol) != CETTA_ATOM_ID_NONE)
            return false;
    }
    if (epoch != space_global_mutation_epoch()) return false;
    t->observer_epoch = epoch;
    t->observer_checked = true;
    return true;
}

static bool petta_result_plain(Atom *a, bool locals, unsigned depth, unsigned *room) {
    if (!a || !depth || !*room || atom_has_registry_refs(a) ||
        atom_has_thread_local_resource(a) || (a->flags & ATOM_FLAG_HAS_PRIVATE_VARIANT_VAR))
        return false;
    --*room;
    if (a->kind != ATOM_EXPR)
        return petta_result_leaf(a, locals);
    if (a->expr.len > *room || atom_is_he_evaluated(a) || atom_is_list_form(a) ||
        atom_petta_value_representation(a) != PETTA_VALUE_ORDINARY)
        return false;
    for (CettaExprIndex i = 0u; i < a->expr.len; ++i)
        if (!petta_result_plain(a->expr.elems[i], locals, depth - 1u, room))
            return false;
    return true;
}

static bool petta_result_enqueue(PettaTemplateFamily *family, SymbolId head, CettaExprLen arity) {
    for (unsigned i = 0u; i < family->count; ++i)
        if (family->heads[i].head == head && family->heads[i].arity == arity)
            return true;
    if (family->count == PETTA_TEMPLATE_FAMILY)
        return false;
    family->heads[family->count++] = (PettaTemplateHead){head, arity};
    return true;
}

/* Static calls must close over the same restricted operations. A computed
 * application still owes a check when the machine discovers its head. */
static bool petta_result_walk(PettaMachineImpl *m, PettaTemplateFamily *family,
        Atom *a, const PettaPlanNode *plan, unsigned depth) {
    if (!depth || !family->remaining || !plan || !a ||
        atom_has_registry_refs(a) || atom_has_thread_local_resource(a))
        return false;
    --family->remaining;
    if (a->kind != ATOM_EXPR)
        return petta_result_leaf(a, true);
    if (!a->expr.len) return true;
    if (a->expr.len != plan->child_count || plan->role == PETTA_PLAN_VALUE ||
        atom_petta_value_representation(a) != PETTA_VALUE_ORDINARY)
        return false;
    Atom *op = a->expr.elems[0];
    CettaExprLen arity = a->expr.len - 1u;
    if (plan->role == PETTA_PLAN_DYNAMIC_CALL) {
        if (op->kind != ATOM_VAR && op->kind != ATOM_EXPR)
            return false;
    } else if (plan->role == PETTA_PLAN_STATIC_CALL) {
        if (op->kind != ATOM_SYMBOL) return false;
        SymbolId head = atom_symbol_current_id(op);
        if (petta_result_primitive(head, arity)) {
            if (petta_machine_program_defines_head(m, head))
                return false;
        } else if (petta_program_head_is_intrinsic(head) ||
                   !petta_result_enqueue(family, head, arity))
            return false;
    } else if (plan->role != PETTA_PLAN_DATA || op->kind != ATOM_SYMBOL)
        return false;
    for (CettaExprIndex i = 0u; i < a->expr.len; ++i)
        if (!petta_result_walk(m, family, a->expr.elems[i], &plan->children[i], depth - 1u))
            return false;
    return true;
}

static bool petta_result_definition(PettaMachineImpl *m, PettaTemplateFamily *family,
        PettaTemplateHead key, const PettaEquationCandidate *e) {
    const PettaEquationActivationLayout *layout = &e->activation_layout;
    Atom *lhs = layout->lhs;
    if (layout->binding != CETTA_RULE_BIND_UNIFY || !lhs || lhs->kind != ATOM_EXPR ||
        lhs->expr.len != key.arity + 1u || atom_head_symbol_id(lhs) != key.head ||
        key.arity > PETTA_TEMPLATE_NODES)
        return false;
    for (CettaExprIndex i = 1u; i <= key.arity; ++i) {
        Atom *x = lhs->expr.elems[i];
        if (x->kind != ATOM_VAR) return false;
        for (CettaExprIndex j = 1u; j < i; ++j)
            if (var_id_eq(x->var_id, lhs->expr.elems[j]->var_id))
                return false;
    }
    return petta_result_walk(m, family, layout->rhs, e->rhs_plan, PETTA_TEMPLATE_DEPTH);
}

/* Recursion adds edges, not a claim of termination. Publication requires
 * one actual return to the original continuation with no alternatives. */
static bool petta_result_family(PettaMachineImpl *m, PettaTemplateHead root) {
    const PettaMachineHost *host = &m->host;
    PettaTemplateFamily family = {.heads = {root}, .count = 1u, .remaining = PETTA_TEMPLATE_NODES};
    for (unsigned i = 0u; i < family.count; ++i) {
        PettaTemplateHead key = family.heads[i];
        SymbolId head = key.head;
        if (petta_program_head_is_intrinsic(head) || space_head_declares_type(m->space, head) ||
            petta_machine_extension_named_arity(m, head, key.arity).known ||
            (host->tabled_relation_contains &&
             host->tabled_relation_contains(host->context, head, key.arity)) ||
            (host->memoized_relation_contains &&
             host->memoized_relation_contains(host->context, head, key.arity)) ||
            (host->translator_rule_contains &&
             host->translator_rule_contains(host->context, head)))
            return false;
        PettaCandidateSnapshotLease lease = {0};
        PettaCandidateSnapshotStats stats = {0};
        if (!host->candidate_snapshot_lease(host->context, m->space, head, &lease, &stats))
            return false;
        bool ok = lease.len == 1u && petta_result_definition(m, &family, key, lease.items);
        petta_program_candidate_snapshot_lease_release(&lease);
        if (!ok) return false;
    }
    return true;
}

static bool petta_result_current(PettaMachineImpl *m, const PettaResultTemplates *t) {
    PettaMachineAuthorityToken current;
    return t->program_epoch == space_global_program_epoch() &&
        space_theory_token_matches_live_space(t->program, m->space) &&
        m->host.answer_authority_token(m->host.context, &current) &&
        petta_machine_authority_token_eq(&t->authority, &current);
}

static PettaResultTemplates *petta_result_store(PettaMachineImpl *m) {
    PettaResultTemplates *t = m->result_templates;
    if (!t) {
        t = cetta_fallible_calloc(1u, sizeof(*t));
        if (!t) return NULL;
        m->result_templates = t;
    } else if (petta_result_current(m, t)) {
        return t;
    } else {
        memset(t->sets, 0, sizeof(t->sets));
        memset(t->proofs, 0, sizeof(t->proofs));
        t->observer_checked = false;
        t->order_exposed = false;
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PETTA_RESULT_INVALIDATE);
    }
    t->program_epoch = space_global_program_epoch();
    t->program = space_theory_token(m->space);
    return m->host.answer_authority_token(m->host.context, &t->authority) ? t : NULL;
}

/* A hash is only a request to consider a repeated call. Reuse always
 * compares the whole closed key. The first sighting stores no syntax. */
static PettaResultLine *petta_result_candidate(PettaResultTemplates *t, uint32_t hash) {
    PettaResultSet *set = &t->sets[(hash ^ (hash >> 16)) % PETTA_TEMPLATE_SETS];
    for (unsigned i = 0u; i < PETTA_TEMPLATE_WAYS; ++i)
        if (set->lines[i].seen && set->lines[i].hash == hash)
            return &set->lines[i];
    set->lines[set->next++ % PETTA_TEMPLATE_WAYS] =
        (PettaResultLine){.seen = true, .hash = hash};
    return NULL;
}

/* Unification sees repeated variables. Standard term order also sees
 * their relative order, which can differ from their traversal order.
 * Seed the existing frame importer with the sorted support. */
static void petta_result_support(Atom *a, Atom **support, size_t *count) {
    if (!atom_has_vars(a)) return;
    if (a->kind == ATOM_VAR) {
        size_t i = 0u;
        while (i < *count &&
               petta_variable_order(support[i]->var_id, a->var_id) < 0) ++i;
        if (i < *count && var_id_eq(support[i]->var_id, a->var_id)) return;
        memmove(support + i + 1u, support + i, (*count - i) * sizeof(*support));
        support[i] = a;
        ++*count;
        return;
    }
    for (CettaExprIndex i = 0u; i < a->expr.len; ++i)
        petta_result_support(a->expr.elems[i], support, count);
}

static __attribute__((noinline)) Atom *petta_result_instantiate(Arena *dst, Atom *value) {
    Atom *roots[PETTA_TEMPLATE_NODES + 1u];
    size_t count = 0u;
    petta_result_support(value, roots, &count);
    roots[count] = value;
    return cetta_instantiate_frame_terms(dst, roots, count + 1u) ? roots[count] : NULL;
}

static __attribute__((noinline)) bool petta_result_enter(
        PettaMachineImpl *m, Atom *call, Atom *expected, uint32_t barrier, bool *taken) {
    if (!m->host.unlimited_transition_budget || m->host.admit_branch_capture ||
        m->host.begin_relation_call || m->host.record_equation_use ||
        m->host.externalize_equation_choices || m->host.prepare_resolved_call ||
        !m->host.answer_authority_token || !m->host.candidate_snapshot_lease ||
        !petta_machine_resume_context_ready(m) || CETTA_COORDINATION_ACTIVE() ||
        petta_semantics_withdrawn_functions() || petta_machine_trace_enabled() ||
        !petta_result_templates_enabled() || !m->goal_len || atom_term_graph_built() ||
        !expected || expected->kind != ATOM_VAR || atom_has_vars(call) ||
        space_has_dependencies(m->space) || m->space->overlay_base ||
        space_equations_may_match_unnamed_head(m->space))
        return false;

    PettaTemplateHead key = {atom_head_symbol_id(call), call->expr.len - 1u};
    if (key.head == SYMBOL_ID_NONE) return false;
    PettaResultTemplates *t = petta_result_store(m);
    if (!t || t->order_exposed) return false;
    PettaTemplateProof *proof = &t->proofs[key.head % PETTA_TEMPLATE_PROOFS];
    bool known = proof->key.head == key.head && proof->key.arity == key.arity;
    if (known && !proof->admitted) return false;
    unsigned room = PETTA_TEMPLATE_NODES;
    if (!petta_result_plain(call, false, PETTA_TEMPLATE_DEPTH, &room)) return false;
    uint32_t hash = atom_hash(call);
    PettaResultLine *line = petta_result_candidate(t, hash);
    /* A previous attempt at this hash reached an unsupported path.
     * Defer further recording until eviction or a change of authority.
     * A collision here can only send a call to ordinary execution. */
    if (!line || (line->call && !line->value)) return false;
    if (!known) {
        bool ok = petta_result_family(m, key);
        if (!petta_result_current(m, t)) return false;
        *proof = (PettaTemplateProof){.key = key, .admitted = ok};
        if (!ok) {
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PETTA_RESULT_FAMILY_DECLINE);
            return false;
        }
    }
    if (!petta_result_observer_admits(m, t)) {
        t->order_exposed = true;
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PETTA_RESULT_FAMILY_DECLINE);
        return false;
    }
    if (line->value && atom_eq(line->call, call)) {
        /* Copy into the current heap, including unchanged subtrees.
         * A frame import maps full variable identities to fresh coordinates.
         * Replacing the epoch alone would merge same-named locals. */
        Atom *value = atom_has_vars(line->value)
            ? petta_result_instantiate(&m->heap, line->value)
            : atom_deep_copy(&m->heap, line->value);
        if (!value) return false;
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PETTA_RESULT_REUSE);
        *taken = true;
        return petta_push_unify(m, value, expected, barrier);
    }
    BindingValue root;
    if (!bindings_resolve_value_preview((Bindings *)search_context_bindings(&m->search),
            binding_value_from_atom(expected), &root) ||
        !root.skeleton || root.skeleton->kind != ATOM_VAR)
        return false;
    if (!t->initialized) {
        if (!arena_try_init_detached(&t->storage)) return false;
        t->initialized = true;
    }
    /* Every hit was copied out. Only this machine can consult the store,
     * and there is no unfinished observation when making space here. */
    if (arena_accounted_live_bytes(&t->storage) > PETTA_TEMPLATE_STORAGE) {
        memset(t->sets, 0, sizeof(t->sets));
        arena_reset_for_reuse(&t->storage, 0u, false);
    }
    *line = (PettaResultLine){.seen = true, .hash = hash,
                             .call = atom_deep_copy(&t->storage, call)};
    if (!line->call) return false;
    t->height = m->goal_len;
    t->choices = m->choice_len;
    t->steps = 0u;
    t->destination = binding_value_variable_id(root);
    t->pending = line;
    m->observing_result = true;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PETTA_RESULT_OBSERVE);
    return false;
}

static void petta_result_decline(PettaMachineImpl *m) {
    m->observing_result = false;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PETTA_RESULT_PATH_DECLINE);
}

/* No extra goal or choice is pushed to observe a return. A declined
 * observation discards only its request to save the answer. */
static __attribute__((noinline)) void petta_result_finish(PettaMachineImpl *m) {
    PettaResultTemplates *t = m->result_templates;
    if (m->goal_len != t->height || m->choice_len != t->choices ||
        t->steps < 24u || !petta_machine_resume_context_ready(m) ||
        !petta_result_current(m, t)) {
        petta_result_decline(m);
        return;
    }
    Bindings *b = (Bindings *)search_context_bindings(&m->search);
    if (!b || b->cycle_state != BINDINGS_CYCLE_ACYCLIC) {
        petta_result_decline(m);
        return;
    }
    BindingValue v = bindings_lookup_value_id(b, t->destination);
    Atom *out = v.skeleton ? bindings_apply_value(b, &m->heap, v) : NULL;
    unsigned room = PETTA_TEMPLATE_NODES;
    if (!out || out->kind != ATOM_EXPR ||
        !petta_result_plain(out, true, PETTA_TEMPLATE_DEPTH, &room)) {
        petta_result_decline(m);
        return;
    }
    t->pending->value = atom_deep_copy(&t->storage, out);
    m->observing_result = false;
    if (t->pending->value)
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PETTA_RESULT_SAVE);
}

/* A variable in head position can become a real call. The ordinary
 * interpreter must still run it, even when it answers like a constructor.
 * A projected head is checked at APPLY_READY, after its value is known. */
static bool petta_result_dynamic(PettaMachineImpl *m, Atom *source) {
    if (!source || source->kind != ATOM_EXPR || !source->expr.len)
        return false;
    Atom *op = source->expr.elems[0];
    if (op->kind == ATOM_EXPR) {
        SymbolId projection = atom_head_symbol_id(op);
        return op->expr.len == 2u &&
               (projection == g_builtin_syms.car_atom || projection == g_builtin_syms.cdr_atom);
    }
    if (op->kind != ATOM_SYMBOL) return false;
    SymbolId head = atom_symbol_current_id(op);
    return !petta_program_head_is_intrinsic(head) &&
        !petta_program_head_applies_at_any_arity(head) &&
        petta_semantics_runtime_head(head) != PETTA_RUNTIME_HEAD_FUNCTION &&
        !petta_machine_has_equations(m, head) &&
        !petta_machine_extension_callable(m, source) &&
        !space_head_declares_type(m->space, head);
}

static __attribute__((noinline)) void petta_result_step(PettaMachineImpl *m, const PettaGoal *g) {
    PettaResultTemplates *t = m->result_templates;
    if (++t->steps > 20000u || m->choice_len < t->choices || m->goal_len < t->height) {
        petta_result_decline(m);
        return;
    }
    switch (g->kind) {
    case PETTA_GOAL_UNIFY:
    case PETTA_GOAL_CONS_READY:
    case PETTA_GOAL_IF_SELECT:
    case PETTA_GOAL_CASE_SELECT:
    case PETTA_GOAL_APPLY_READY:
        return;
    case PETTA_GOAL_SOLVE:
    case PETTA_GOAL_SOLVE_ACTIVATION:
    case PETTA_GOAL_CALL_READY:
    case PETTA_GOAL_CALL_READY_RESOLVED:
        if (!g->plan || (g->plan->role == PETTA_PLAN_DYNAMIC_CALL &&
                         !petta_result_dynamic(m, g->first)))
            petta_result_decline(m);
        return;
    default:
        petta_result_decline(m);
        return;
    }
}
