/* Each step of a Boolean list scan can exclude a finite set of queries.
 * Equality emits a singleton, disjunction takes a union. The state and
 * the tail of the recursion must be independent of the query. A second
 * equation gives the constant decision on the empty list. */
typedef struct {
    SymbolId operation;
    bool left_state, right_state;
} OemProjection;

struct OemFiniteScan {
    SymbolId nil, cons;
    SymbolId literal[2];
    bool hit;
    int64_t stride;
    uint8_t query, state, list, count;
    /* Two coordinates, and three binary operations on ordered pairs. */
    OemProjection keys[2 + 3 * 2 * 2];
};

/* Cache the inputs by value. No pointer to a row, slot or trail can
 * survive a backtrack here. The program owns the immutable law. */
typedef struct {
    const OemFiniteScan *law;
    CettaMamIntSet set;
    int64_t initial;
    int64_t items[64];
    unsigned count;
} OemFiniteIndex;

static bool oem_scan_operation(const OemMeasureProof *p, SymbolId op) {
    return p->host->builtin_allowed(p->host->context, op) && !om_declared(p->program, op) &&
        !space_equations_may_match_known_head(p->program->space, op);
}

static bool oem_scan_field(Atom *value, Atom *item, Atom *state, bool *is_state) {
    *is_state = oem_same_variable(value, state);
    return *is_state || oem_same_variable(value, item);
}

static bool oem_scan_keys(OemMeasureProof *p, OemFiniteScan *law,
                          Atom *test, Atom *q, Atom *item, Atom *state) {
    if (!p->remaining || atom_is_list_form(test)) return false;
    --p->remaining;
    if (om_form(test, g_builtin_syms.op_or, 2))
        return oem_scan_operation(p, g_builtin_syms.op_or) &&
            oem_scan_keys(p, law, test->expr.elems[1], q, item, state) &&
            oem_scan_keys(p, law, test->expr.elems[2], q, item, state);
    if (!om_form(test, g_builtin_syms.op_eq, 2)) return false;
    Atom *a = test->expr.elems[1], *b = test->expr.elems[2];
    Atom *key = oem_same_variable(a, q) ? b : oem_same_variable(b, q) ? a : NULL;
    if (!key || atom_is_list_form(key)) return false;
    OemProjection projection = {0};
    if (!oem_scan_field(key, item, state, &projection.left_state)) {
        SymbolId op = atom_head_symbol_id(key);
        if ((op != g_builtin_syms.op_plus && op != g_builtin_syms.op_minus &&
             op != g_builtin_syms.op_mul) || !om_form(key, op, 2) ||
            !oem_scan_operation(p, op) ||
            !oem_scan_field(key->expr.elems[1], item, state, &projection.left_state) ||
            !oem_scan_field(key->expr.elems[2], item, state, &projection.right_state))
            return false;
        projection.operation = op;
    }
    for (unsigned i = 0; i < law->count; ++i) {
        OemProjection prev = law->keys[i];
        if (prev.operation == projection.operation &&
            prev.left_state == projection.left_state &&
            prev.right_state == projection.right_state)
            return true;
    }
    if (law->count == sizeof(law->keys) / sizeof(*law->keys)) return false;
    law->keys[law->count++] = projection;
    return true;
}

static bool oem_scan_literal(Atom *term, OemFiniteScan *law, bool hit) {
    bool truth;
    if (!petta_semantics_truth_value(term, &truth)) return false;
    if (!hit) law->hit = !truth;
    else if (truth != law->hit) return false;
    law->literal[hit] = term->kind == ATOM_SYMBOL ? atom_symbol_current_id(term) : SYMBOL_ID_NONE;
    return true;
}

static OemFiniteScan *oem_finite_scan(CettaOpenEquationProgram *program,
        PettaProgram *petta, const CettaOpenEquationHost *host,
        SymbolId head, uint32_t arity, const PettaEquationCandidate *rows) {
    if (!host || !host->builtin_allowed || host->evaluates_instances ||
        om_declared(program, head) || om_declared(program, g_builtin_syms.if_text) ||
        (space_may_have_equational_aliases(program->space) &&
         space_theory_head_reaches_equational(
             program->space, head,
             CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL |
                 CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) != SPACE_THEORY_REACH_NO)) return NULL;
    Atom *eq[2] = {rows[0].equation, rows[1].equation};
    /* Both clauses were compiled at this arity with unifying heads. */
    if (!om_form(eq[0]->expr.elems[2], g_builtin_syms.if_text, 3)) {
        eq[0] = rows[1].equation;
        eq[1] = rows[0].equation;
    }
    Atom *branch = eq[0]->expr.elems[2];
    if (!om_form(branch, g_builtin_syms.if_text, 3)) return NULL;
    OemFiniteScan law = {0};
    if (!oem_scan_literal(eq[1]->expr.elems[2], &law, false) ||
        !oem_scan_literal(branch->expr.elems[2], &law, true)) return NULL;
    Atom **lhs = eq[0]->expr.elems[1]->expr.elems;
    Atom **base = eq[1]->expr.elems[1]->expr.elems;
    OemMeasureProof proof = {.program = program, .petta = petta, .host = host,
                             .remaining = 128u};
    OemMeasureEnv vars = {0}, empty = {0};
    Atom *item = NULL, *tail = NULL;
    for (unsigned i = 1; i <= arity; ++i) {
        if (lhs[i]->kind == ATOM_VAR) {
            if (!om_bind(&vars, lhs[i], (OemMeasured){0}) ||
                !om_bind(&empty, base[i], (OemMeasured){0})) return NULL;
        } else {
            if (item || base[i]->kind != ATOM_SYMBOL || lhs[i]->kind != ATOM_EXPR ||
                lhs[i]->expr.len != 3 || atom_is_list_form(lhs[i]) ||
                !om_data(&proof, base[i]) || !om_data(&proof, lhs[i])) return NULL;
            item = lhs[i]->expr.elems[1];
            tail = lhs[i]->expr.elems[2];
            if (!om_bind(&vars, item, (OemMeasured){0}) ||
                !om_bind(&vars, tail, (OemMeasured){0})) return NULL;
            law.list = i - 1;
            law.nil = atom_symbol_current_id(base[i]);
            law.cons = atom_head_symbol_id(lhs[i]);
        }
    }
    if (!item || law.nil == law.cons || !oem_scan_operation(&proof, g_builtin_syms.op_eq) ||
        space_equations_may_match_known_head(program->space, g_builtin_syms.if_text))
        return NULL;
    Atom *call = branch;
    while (om_form(call, g_builtin_syms.if_text, 3)) {
        if (!proof.remaining || atom_is_list_form(call) ||
            !atom_eq(call->expr.elems[2], branch->expr.elems[2]))
            return NULL;
        --proof.remaining;
        call = call->expr.elems[3];
    }
    if (!om_form(call, head, arity) || atom_is_list_form(call) ||
        !oem_same_variable(tail, call->expr.elems[law.list + 1])) return NULL;
    Atom *q = NULL, *state = NULL;
    for (unsigned i = 1; i <= arity; ++i) {
        if (i - 1 == law.list) continue;
        Atom *arg = call->expr.elems[i];
        if (oem_same_variable(arg, lhs[i])) {
            if (q) return NULL;
            q = lhs[i];
            law.query = i - 1;
        } else {
            if (state || !om_form(arg, g_builtin_syms.op_plus, 2) || atom_is_list_form(arg) ||
                !oem_scan_operation(&proof, g_builtin_syms.op_plus) ||
                !oem_same_variable(arg->expr.elems[1], lhs[i])) return NULL;
            Atom *delta = arg->expr.elems[2];
            if (delta->kind != ATOM_GROUNDED || delta->ground.gkind != GV_INT) return NULL;
            state = lhs[i];
            law.state = i - 1;
            law.stride = delta->ground.ival;
        }
    }
    if (!q || (arity == 3 && !state)) return NULL;
    for (Atom *arm = branch; arm != call; arm = arm->expr.elems[3])
        if (!oem_scan_keys(&proof, &law, arm->expr.elems[1], q, item, state)) return NULL;
    if (!oem_algebraic_recursive_protocol(program, petta, host, head, arity) ||
        (program->read_heads_complete && (!oem_record_read_names(program, eq[0]) ||
                                         !oem_record_read_names(program, eq[1]))))
        return NULL;
    const char *reference = getenv("CETTA_MAM_FINITE_SCAN_REFERENCE");
    if (reference && strcmp(reference, "1") == 0) return NULL;
    OemFiniteScan *result = malloc(sizeof(*result));
    if (result) *result = law;
    return result;
}
