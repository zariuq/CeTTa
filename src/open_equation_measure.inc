/* Prove a property of the source equations before selecting a call
 * site. The domain distinguishes a list with measure m from a number
 * equal to m. Constructors and recursion are checked on both arms.
 * Every unhandled operation leaves the original program in place. */
typedef enum { OM_ITEM, OM_LIST, OM_NAT } OemMeasureSort;
typedef struct {
    OemMeasureSort sort;
    CettaMamMeasure size;
} OemMeasured;
typedef struct {
    Atom *vars[4];
    OemMeasured values[4];
    unsigned count;
    SymbolId induction;
    Atom *tail;
    unsigned arity;
    OemMeasureSort result;
} OemMeasureEnv;
typedef struct {
    CettaOpenEquationProgram *program;
    PettaProgram *petta;
    const CettaOpenEquationHost *host;
    SymbolId nil, cons, pair;
    VarId input;
    unsigned remaining;
} OemMeasureProof;

static const OemMeasured om_left = {OM_LIST, {0, 1, 0}};
static const OemMeasured om_right = {OM_LIST, {0, 0, 1}};
static const CettaMamMeasure om_one = {1, 0, 0};

static bool om_bind(OemMeasureEnv *env, Atom *var, OemMeasured value) {
    if (var->kind != ATOM_VAR || env->count == 4u) return false;
    for (unsigned i = 0; i < env->count; ++i)
        if (oem_same_variable(var, env->vars[i])) return false;
    env->vars[env->count] = var;
    env->values[env->count++] = value;
    return true;
}

static bool om_form(const Atom *t, SymbolId op, unsigned arity) {
    return t->kind == ATOM_EXPR && t->expr.len == arity + 1u &&
        atom_is_symbol_id(t->expr.elems[0], op);
}

/* A type changes what a call of its own name is asked for. So a
 * derivation asks each name it goes through, never the whole space. */
static bool om_declared(const CettaOpenEquationProgram *program, SymbolId head) {
    return space_head_declares_stored_type(program->space, head);
}

/* Read every alternative. An extra rule or a different dispatch
 * protocol invalidates the induction, including on an unvisited case. */
static bool om_equations(OemMeasureProof *p, SymbolId head, unsigned arity,
                         PettaEquationCandidate **rows, size_t *count) {
    if (!head || om_declared(p->program, head) ||
        !oem_algebraic_recursive_protocol(p->program, p->petta, p->host, head, arity) ||
        !petta_program_candidate_snapshot(p->petta, p->program->space, head, rows, count))
        return false;
    for (size_t i = 0; i < *count; ++i) {
        Atom *eq = (*rows)[i].equation;
        if ((*rows)[i].activation_layout.binding != CETTA_RULE_BIND_UNIFY ||
            !eq || eq->kind != ATOM_EXPR || eq->expr.len != 3u ||
            !om_form(eq->expr.elems[1], head, arity) ||
            (p->program->read_heads_complete && !oem_record_read_names(p->program, eq)))
            return false;
    }
    return *count > 0;
}

static bool om_read(OemMeasureProof *, const OemMeasureEnv *, Atom *, OemMeasured *);

/* Check the homomorphism proposed by the empty case. The step case
 * has independent indeterminates for the tail and the second list.
 * Induction may only appeal to the direct tail. */
static bool om_fold(OemMeasureProof *p, SymbolId head, Atom *base, Atom *step,
                    unsigned n, OemMeasureSort *sort) {
    if (!atom_is_symbol_id(base->expr.elems[1]->expr.elems[1], p->nil))
        return false;
    OemMeasureEnv env = {0};
    OemMeasured value;
    if (n == 2 && !om_bind(&env, base->expr.elems[1]->expr.elems[2], om_right))
        return false;
    CettaMamMeasure expected = {0};
    if (n == 2) expected = om_right.size;
    if (!om_read(p, &env, base->expr.elems[2], &value) || value.sort == OM_ITEM ||
        !cetta_mam_measure_equal(value.size, expected)) return false;
    *sort = value.sort;
    Atom **lhs = step->expr.elems[1]->expr.elems;
    if (!om_form(lhs[1], p->cons, 2)) return false;
    env = (OemMeasureEnv){.induction = head, .arity = n, .result = *sort,
                          .tail = lhs[1]->expr.elems[2]};
    if (!om_bind(&env, lhs[1]->expr.elems[1], (OemMeasured){0}) ||
        !om_bind(&env, env.tail, om_left) ||
        (n == 2 && !om_bind(&env, lhs[2], om_right))) return false;
    expected.left = 1;
    expected.constant = 1;
    return om_read(p, &env, step->expr.elems[2], &value) && value.sort == *sort &&
        cetta_mam_measure_equal(value.size, expected);
}

static bool om_read(OemMeasureProof *p, const OemMeasureEnv *env,
                    Atom *t, OemMeasured *v) {
    if (!p->remaining) return false;
    --p->remaining;
    if (t->kind == ATOM_VAR) {
        for (unsigned i = 0; i < env->count; ++i)
            if (oem_same_variable(t, env->vars[i])) {
                *v = env->values[i];
                return true;
            }
        return false;
    }
    if (atom_is_symbol_id(t, p->nil)) {
        *v = (OemMeasured){.sort = OM_LIST};
        return true;
    }
    if (t->kind == ATOM_GROUNDED && t->ground.gkind == GV_INT &&
        t->ground.ival >= 0 && t->ground.ival <= UINT32_MAX) {
        *v = (OemMeasured){OM_NAT, {(uint32_t)t->ground.ival, 0, 0}};
        return true;
    }
    if (t->kind != ATOM_EXPR || t->expr.len < 2 || t->expr.len > 3) return false;
    Atom **xs = t->expr.elems;
    SymbolId head = atom_head_symbol_id(t);
    unsigned n = (unsigned)t->expr.len - 1u;
    OemMeasured a[2];
    for (unsigned i = 0; i < n; ++i)
        if (!om_read(p, env, xs[i+1], &a[i])) return false;
    if (head == p->cons && n == 2) {
        v->sort = OM_LIST;
        return a[1].sort == OM_LIST &&
            cetta_mam_measure_add(om_one, a[1].size, &v->size);
    }
    if (head == g_builtin_syms.op_plus && n == 2) {
        v->sort = OM_NAT;
        return a[0].sort == OM_NAT && a[1].sort == OM_NAT &&
            cetta_mam_measure_add(a[0].size, a[1].size, &v->size);
    }
    if (!head || a[0].sort != OM_LIST || (n == 2 && a[1].sort != OM_LIST))
        return false;
    if (head == env->induction) {
        if (n != env->arity || !oem_same_variable(xs[1], env->tail)) return false;
        v->sort = env->result;
    } else {
        PettaEquationCandidate *rows = NULL;
        size_t count = 0;
        bool ok = om_equations(p, head, n, &rows, &count);
        if (ok && count == 1) {
            /* Unfold a nonrecursive helper in its own lexical environment. */
            Atom *eq = rows[0].equation;
            OemMeasureEnv body = {0};
            for (unsigned i = 0; i < n && ok; ++i)
                ok = om_bind(&body, eq->expr.elems[1]->expr.elems[i+1], a[i]);
            ok = ok && om_read(p, &body, eq->expr.elems[2], v);
            free(rows);
            return ok;
        }
        if (ok && count == 2) {
            unsigned base = atom_is_symbol_id(rows[0].equation->expr.elems[1]->expr.elems[1],
                                               p->nil) ? 0u : 1u;
            ok = om_fold(p, head, rows[base].equation, rows[1u-base].equation, n, &v->sort);
        } else ok = false;
        free(rows);
        if (!ok) return false;
    }
    v->size = a[0].size;
    return n == 1 || cetta_mam_measure_add(v->size, a[1].size, &v->size);
}

/* Each returned pair has total length equal to the input length.
 * Neither order, coverage of the cuts nor absence of duplicates is
 * required. In a recursive arm substitute the smaller pair's sum for
 * the tail length, then check the constructor equation. */
static bool om_row(OemMeasureProof *p, SymbolId producer, Atom *equation) {
    Atom *arg = equation->expr.elems[1]->expr.elems[1];
    Atom *body = equation->expr.elems[2];
    OemMeasureEnv env = {0};
    CettaMamMeasure expected = {0};
    if (!atom_is_symbol_id(arg, p->nil)) {
        if (!om_form(arg, p->cons, 2)) return false;
        Atom *tail = arg->expr.elems[2];
        OemMeasured previous = om_left;
        if (om_form(body, g_builtin_syms.let, 3)) {
            Atom **parts = body->expr.elems;
            if (!om_form(parts[1], p->pair, 2) || !om_form(parts[2], producer, 1) ||
                !oem_same_variable(parts[2]->expr.elems[1], tail) ||
                !om_bind(&env, parts[1]->expr.elems[1], om_left) ||
                !om_bind(&env, parts[1]->expr.elems[2], om_right)) return false;
            previous.size.right = 1;
            body = parts[3];
        }
        if (!om_bind(&env, arg->expr.elems[1], (OemMeasured){0}) ||
            !om_bind(&env, tail, previous)) return false;
        expected = previous.size;
        expected.constant = 1;
    }
    OemMeasured a, b;
    CettaMamMeasure sum;
    return om_form(body, p->pair, 2) &&
        om_read(p, &env, body->expr.elems[1], &a) && a.sort == OM_LIST &&
        om_read(p, &env, body->expr.elems[2], &b) && b.sort == OM_LIST &&
        cetta_mam_measure_add(a.size, b.size, &sum) &&
        cetta_mam_measure_equal(sum, expected);
}

/* Ask the same host that interprets the producer whether these heads
 * are constructors. The host recorder retains the negative reads. */
static bool om_data(OemMeasureProof *p, Atom *term) {
    SymbolId head = term->kind == ATOM_SYMBOL ? atom_symbol_current_id(term) : atom_head_symbol_id(term);
    if (!head || symbol_id_is_builtin(head) || om_declared(p->program, head) ||
        space_equations_may_match_known_head(p->program->space, head))
        return false;
    return term->kind == ATOM_SYMBOL ||
        (p->host->head_callable &&
         !p->host->head_callable(p->host->context, p->program->space, term));
}

static bool om_producer(OemMeasureProof *p, SymbolId producer) {
    PettaEquationCandidate *rows = NULL;
    size_t count = 0;
    bool ok = om_equations(p, producer, 1, &rows, &count);
    for (size_t i = 0; ok && i < count; ++i) {
        Atom *pat = rows[i].equation->expr.elems[1]->expr.elems[1];
        if (!om_data(p, pat)) ok = false;
        else if (pat->kind == ATOM_SYMBOL) p->nil = atom_symbol_current_id(pat);
        else if (pat->kind == ATOM_EXPR && pat->expr.len == 3)
            p->cons = atom_head_symbol_id(pat);
        else ok = false;
    }
    ok = ok && p->nil && p->cons && p->nil != p->cons && p->pair != p->cons &&
        p->pair != p->nil;
    for (size_t i = 0; ok && i < count; ++i)
        ok = om_row(p, producer, rows[i].equation);
    free(rows);
    return ok;
}

/* The inner expression mentions only the enclosing input. It still
 * runs in place on every occurrence, including any choices it makes.
 * Only the outer pure call can share a result at an equal integer. */
static bool om_input_only(const OemMeasureProof *p, Atom *term) {
    VarId *vars = NULL;
    uint32_t len = 0, cap = 0;
    bool ok = atom_has_vars(term) && oem_leg_vars(term, &vars, &len, &cap, 0) &&
              len == 1 && var_id_eq(vars[0], p->input);
    free(vars);
    return ok;
}

/* Follow the source occurrence's own plan. A second occurrence of
 * the same operation elsewhere is not licensed by this derivation. */
static bool om_site(OemMeasureProof *p, const OemMeasureEnv *env, Atom *term,
                    const PettaPlanNode *plan, uint32_t first_step) {
    if (!plan || !p->remaining || term->kind != ATOM_EXPR || !term->expr.len) return false;
    --p->remaining;
    CettaOpenEquationProgram *program = p->program;
    if (term->expr.len == 2 && term->expr.elems[1]->kind == ATOM_EXPR) {
        SymbolId head = atom_head_symbol_id(term);
        for (uint32_t i = first_step; i < program->step_len; ++i) {
            const OemStep *enter = &program->steps[i];
            if (enter->kind != OEM_S_ENTRY || enter->op != head ||
                enter->relation >= program->host_plan_len ||
                program->host_plans[enter->relation] != plan ||
                enter->target <= i || enter->target > program->step_len) continue;
            uint32_t pc = enter->target - 1;
            const OemStep *call = &program->steps[pc];
            if (call->kind != OEM_S_CALL || call->arg_count != 1 ||
                program->relations[call->relation].head != head) break;
            Atom *operand = term->expr.elems[1];
            if (om_input_only(p, operand)) {
                program->measure = (OemMeasureLaw){.pc = pc, .nil = p->nil, .cons = p->cons,
                                                  .by_input = true};
                return true;
            }
            OemMeasured arg;
            if (om_read(p, env, operand, &arg) && arg.sort == OM_NAT &&
                arg.size.left && arg.size.left == arg.size.right) {
                program->measure = (OemMeasureLaw){.pc = pc, .nil = p->nil, .cons = p->cons,
                                                  .law = arg.size};
                return true;
            }
        }
    }
    /* A binding or control form can change the scope or demand of its
     * children. Descend only through data constructors. */
    if (!om_data(p, term)) return false;
    for (CettaExprIndex i = 1; i < term->expr.len; ++i)
        if (om_site(p, env, term->expr.elems[i], petta_plan_child(plan, i), first_step))
            return true;
    return false;
}

static bool om_debug(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *opt = getenv("CETTA_OPEN_EQUATIONS_DEBUG");
        enabled = opt && strcmp(opt, "measure") == 0;
    }
    return enabled;
}

static void oem_prove_measure(CettaOpenEquationProgram *program, PettaProgram *petta,
                              const CettaOpenEquationHost *host,
                              const PettaEquationCandidate *row, uint32_t first_step) {
    const PettaPlanNode *plan = row->rhs_plan;
    if (!plan || !cetta_control_operation_binding_layout(plan->computation.control, 1u))
        return;
    Atom *lhs = row->equation->expr.elems[1], *rhs = row->equation->expr.elems[2];
    if (!om_form(rhs, g_builtin_syms.let, 3) || lhs->expr.len != 2u ||
        lhs->expr.elems[1]->kind != ATOM_VAR) return;
    Atom *pat = rhs->expr.elems[1], *source = rhs->expr.elems[2];
    if (pat->kind != ATOM_EXPR || pat->expr.len != 3 || source->kind != ATOM_EXPR ||
        source->expr.len != 2 || !oem_same_variable(source->expr.elems[1], lhs->expr.elems[1]))
        return;
    const char *reference = getenv("CETTA_MAM_MEASURE_REFERENCE");
    if (reference && strcmp(reference, "1") == 0) return;
    /* The derivation is optional. Its work bound also limits cycles in
     * transparent definitions and depth of symbolic substitution. */
    OemMeasureProof p = {.program = program, .petta = petta, .host = host,
                         .pair = atom_head_symbol_id(pat), .input = lhs->expr.elems[1]->var_id,
                         .remaining = 128u};
    OemMeasureEnv env = {0};
    if (!p.pair || !host || host->evaluates_instances ||
        om_declared(program, atom_head_symbol_id(lhs)) ||
        om_declared(program, g_builtin_syms.op_plus) || om_declared(program, g_builtin_syms.let) ||
        (space_may_have_equational_aliases(program->space) &&
         space_theory_head_reaches_equational(
             program->space, atom_head_symbol_id(lhs),
             CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL |
                 CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) != SPACE_THEORY_REACH_NO) ||
        !host->builtin_allowed || !host->builtin_allowed(host->context, g_builtin_syms.op_plus) ||
        space_equations_may_match_known_head(program->space, g_builtin_syms.op_plus) ||
        space_equations_may_match_known_head(program->space, g_builtin_syms.let) ||
        !om_bind(&env, pat->expr.elems[1], om_left) ||
        !om_bind(&env, pat->expr.elems[2], om_right) ||
        oem_same_variable(pat->expr.elems[1], lhs->expr.elems[1]) ||
        oem_same_variable(pat->expr.elems[2], lhs->expr.elems[1])) return;
    bool rows = om_data(&p, pat) && om_producer(&p, atom_head_symbol_id(source));
    bool valid = rows && om_site(&p, &env, rhs->expr.elems[3], petta_plan_child(plan, 3), first_step);
    if (om_debug()) {
        if (valid && program->measure.by_input)
            fprintf(stderr, "measure: outer input at step %u\n", program->measure.pc);
        else if (valid)
            fprintf(stderr, "measure: proved at step %u, constant=%u left=%u right=%u\n",
                    program->measure.pc, program->measure.law.constant,
                    program->measure.law.left, program->measure.law.right);
        else fprintf(stderr, "measure: no proof for %s\n", rows ? "operand" : "producer");
    }
}
