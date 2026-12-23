/* Operations on types, over the current telescope. A body is asked in the
 * context that its operation extends. A type binder shifts the free type
 * variables of the context. */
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

/* An operand of the former. The variable of a body stands for the entry
 * with which its operation has extended the context. */
static MgTm *term_part(MgTm *m, unsigned operand) {
    return operand == MI_X ? m->x : m->f;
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
    if (op == MI_INFER || op == MI_CHECK_CLOSED) {
        MgTm *part = term_part(m, proof_op(p, first));
        if (op == MI_CHECK_CLOSED)
            return part->fv ? bad_type(c, "open term under a type variable or applied to a type") :
                   type_answer(goal, depth, terms, proof_arg(p, expr, 1));
        /* An application asks for the function's type twice. */
        if (proof_op(p, first) != MI_F) return infer_rec(goal->run, depth, terms, part);
        if (!goal->function) goal->function = infer_rec(goal->run, depth, terms, part);
        return goal->function;
    }
    if (op == MI_POLYMORPHIC) {
        if (depth == UINT32_MAX) { mg_fail(c, MG_CAPACITY, "type depth"); return NULL; }
        MgTpList *shifted = terms ? mg_tplist_shift1(c, terms) : NULL;
        if (terms && !shifted) return NULL;
        MgTp *body = type_answer(goal, depth+1, shifted, proof_arg(p, first, 0));
        return body ? mg_tp_all(s, body) : NULL;
    }
    MgTp *a = type_answer(goal, depth, terms, first);
    if (!a) return NULL;
    switch (op) {
    case MI_DOMAIN: case MI_RANGE:
        if (a->tag != MG_TP_ARR) return bad_type(c, "application of a non-function");
        return op == MI_DOMAIN ? a->a : a->b;
    case MI_PLAIN:
        if (mg_tp_plain_wf(a, depth)) return a;
        return bad_type(c, m->tag == MG_TM_TAP ? "ill-formed type argument" :
                        m->tag == MG_TM_LAM ? "ill-formed binder type" : "ill-formed quantifier type");
    case MI_UNDER_TERM: {
        MgTpList *inner = mg_tplist_cons(s, a, terms);
        if (!inner) return mg_oom(c);
        return type_answer(goal, depth, inner, proof_arg(p, proof_arg(p, expr, 1), 0));
    }
    case MI_EXPECT: case MI_ARROW: case MI_SPECIALIZE: {
        MgTp *b = type_answer(goal, depth, terms, proof_arg(p, expr, 1));
        if (!b) return NULL;
        if (op == MI_ARROW) return mg_tp_arr(s, a, b);
        if (op == MI_SPECIALIZE)
            return b->tag == MG_TP_ALL ? mg_tp_instantiate(c, b->a, 0, a) :
                   bad_type(c, "type application of a monomorphic term");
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
