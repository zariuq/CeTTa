/* Type operations over the current telescope. An opened term body is
 * interpreted in the extended context, including the shift of all free
 * type variables when crossing a type binder. */
typedef struct {
    InferRun *run;
    MgTm *term;
    MgTp *function;
} TypeQuestion;

static MgTp *infer_rec(InferRun *run, uint32_t depth, MgTpList *terms, MgTm *m);

static MgTp *bad_type(MgCheck *c, const char *why) {
    mg_fail(c, MG_REFUSED, why);
    return NULL;
}

static MgTp *type_answer(TypeQuestion *goal, uint32_t depth, MgTpList *terms, uint32_t expr) {
    MgCheck *c = goal->run->c;
    MgStore *s = ST(c);
    MgTm *m = goal->term;
    const CettaProofProgram *p = c->procedure;
    unsigned op = proof_op(p, expr);
    switch (op) {
    case MI_A: return m->tp;
    case MI_LOOKUP: {
        MgTp *t = tplist_nth(terms, m->n);
        return t ? t : bad_type(c, "unbound term variable");
    }
    case MI_DECLARED: {
        const MgDecl *d = mg_env_lookup(c, m->n, MG_NS_TERM);
        return d ? d->type : bad_type(c, "unknown term");
    }
    case MI_BUILTIN: {
        MgTheory *world = c->env.theory;
        MgTp *t = m->n < world->prim_len ? world->prims[m->n] : NULL;
        return t ? t : bad_type(c, "not a primitive of the selected theory");
    }
    case MI_PROP: return s->tp_prop;
    case MI_PREFIX: return bad_type(c, "type quantifier outside a proposition prefix");
    }
    uint32_t first = proof_arg(p, expr, 0);
    if (op == MI_TYPE_OF) {
        switch (proof_op(p, first)) {
        case MI_F:
            if (!goal->function) goal->function = infer_rec(goal->run, depth, terms, m->f);
            return goal->function;
        case MI_X: return infer_rec(goal->run, depth, terms, m->x);
        case MI_B:
            if (proof_op(p, proof_arg(p, first, 0)) == PROOF_VARIABLE)
                return infer_rec(goal->run, depth, terms, m->f);
        }
        return bad_type(c, "term operand");
    }
    if (op == MI_UNDER_TYPE) {
        if (depth == UINT32_MAX) { mg_fail(c, MG_CAPACITY, "type depth"); return NULL; }
        MgTpList *shifted = terms ? mg_tplist_shift1(c, terms) : NULL;
        if (terms && !shifted) return NULL;
        return type_answer(goal, depth+1, shifted, proof_arg(p, first, 0));
    }
    MgTp *a = type_answer(goal, depth, terms, first);
    if (!a) return NULL;
    switch (op) {
    case MI_ARROW_HEAD:
        return a->tag == MG_TP_ARR ? a : bad_type(c, "application of a non-function");
    case MI_DOMAIN: return a->tag == MG_TP_ARR ? a->a : NULL;
    case MI_RANGE: return a->tag == MG_TP_ARR ? a->b : NULL;
    case MI_ALL_BODY:
        return a->tag == MG_TP_ALL ? a->a : bad_type(c, "type application of a monomorphic term");
    case MI_PLAIN:
        if (mg_tp_plain_wf(a, depth)) return a;
        return bad_type(c, m->tag == MG_TM_TAP ? "ill-formed type argument" :
                        m->tag == MG_TM_LAM ? "ill-formed binder type" : "ill-formed quantifier type");
    case MI_POLYMORPHIC: return mg_tp_all(s, a);
    case MI_UNDER_TERM: {
        MgTpList *inner = mg_tplist_cons(s, a, terms);
        if (!inner) return mg_oom(c);
        return type_answer(goal, depth, inner, proof_arg(p, proof_arg(p, expr, 1), 0));
    }
    case MI_EXPECT: case MI_ARROW: case MI_SPECIALIZE: {
        MgTp *b = type_answer(goal, depth, terms, proof_arg(p, expr, 1));
        if (!b) return NULL;
        if (op == MI_ARROW) return mg_tp_arr(s, a, b);
        if (op == MI_SPECIALIZE) return mg_tp_instantiate(c, b, 0, a);
        if (a != b) {
            if (m->tag == MG_TM_ALL) return bad_type(c, "quantifier body is not a proposition");
            if (m->tag == MG_TM_IMP)
                return bad_type(c, expr == p->answers[MI_TM+MG_TM_IMP-1] ?
                    "implication antecedent is not a proposition" : "implication consequent is not a proposition");
            return bad_type(c, "argument type mismatch");
        }
        return type_answer(goal, depth, terms, proof_arg(p, expr, 2));
    }
    default: return bad_type(c, "type operation");
    }
}
