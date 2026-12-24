/* Operations on theorems. The questions about the parts of a proof share
 * one memo indexed by proof and context. A theorem is a proposition proved
 * in the context where the proof stands. */
typedef struct {
    LazyRun *run;
    MgPf *proof;
    uint32_t exposed;
    MgTm *head;
} ProofQuestion;

static MgTm *lazy_infer(LazyRun *, MgCtx *, MgPf *, uint64_t *);
static MgTm *theorem_answer(ProofQuestion *, MgCtx *, uint32_t);

/* The outermost connective of a theorem, which an elimination needs. */
static MgTm *theorem_with(ProofQuestion *goal, MgCtx *ctx, uint32_t expr, unsigned tag) {
    MgTm *t = theorem_answer(goal, ctx, expr);
    if (!t || t->tag == tag) return t;
    return lazy_refuse(goal->run->c,
        tag == MG_TM_ALL ? "term application needs a quantified premise" :
        tag == MG_TM_IMP ? "proof application needs an implication premise" :
                           "type application needs a type-quantified premise");
}

static MgTm *term_operand(ProofQuestion *goal, MgCtx *ctx, uint32_t expr) {
    const CettaProofProgram *p = goal->run->c->procedure;
    switch (proof_op(p, expr)) {
    case MI_X: return goal->proof->t;
    case MI_ANTECEDENT: {
        MgTm *t = theorem_with(goal, ctx, proof_arg(p, expr, 0), MG_TM_IMP);
        return t ? t->f : NULL;
    }
    default: return lazy_refuse(goal->run->c, "term operand");
    }
}

static MgTp *type_operand(ProofQuestion *goal, MgCtx *ctx, uint32_t expr) {
    MgCheck *c = goal->run->c;
    const CettaProofProgram *p = c->procedure;
    uint32_t first = proof_arg(p, expr, 0);
    switch (proof_op(p, expr)) {
    case MI_PROP: return ST(c)->tp_prop;
    case MI_A: return goal->proof->tp;
    case MI_INFER: {
        MgTm *t = term_operand(goal, ctx, first);
        return t ? mg_infer(c, ctx->depth, ctx->terms, t) : NULL;
    }
    case MI_PLAIN: {
        MgTp *a = type_operand(goal, ctx, first);
        if (a && !mg_tp_plain_wf(a, ctx->depth)) {
            lazy_refuse(c, goal->proof->tag == MG_PF_TPAP ?
                        "ill-formed type argument" : "ill-formed quantifier type");
            return NULL;
        }
        return a;
    }
    case MI_DOMAIN_OF: {
        MgTm *t = theorem_with(goal, ctx, first, MG_TM_ALL);
        return t ? t->tp : NULL;
    }
    default: lazy_refuse(c, "type operand"); return NULL;
    }
}

/* A context with one more entry, and the body of an operation there. */
static MgTm *theorem_below(ProofQuestion *goal, MgCtx *inner, const CettaProofProgram *p,
                           uint32_t scope) {
    return inner ? theorem_answer(goal, inner, proof_arg(p, scope, 0)) : NULL;
}

static MgTm *theorem_answer(ProofQuestion *goal, MgCtx *ctx, uint32_t expr) {
    MgCheck *c = goal->run->c;
    MgStore *s = ST(c);
    MgPf *pf = goal->proof;
    const CettaProofProgram *p = c->procedure;
    unsigned op = proof_op(p, expr);
    uint32_t first = proof_arg(p, expr, 0), second = proof_arg(p, expr, 1);
    switch (op) {
    case MI_MISSING: return lazy_refuse(c, "automation placeholder is not a proof");
    case MI_HYP: {
        MgTm *t = tmlist_nth(ctx->hyps, pf->n);
        return t ? t : lazy_refuse(c, "no such hypothesis");
    }
    case MI_CITE: {
        const MgDecl *d = mg_env_lookup(c, pf->n, MG_NS_KNOWN);
        return d ? d->prop : lazy_refuse(c, "unknown proposition");
    }
    case MI_PROVE: {
        MgPf *part = proof_op(p, first) == MI_Q ? pf->q : pf->p;
        uint64_t address = 0;
        return lazy_infer(goal->run, ctx, part, &address);
    }
    case MI_HEAD: {
        if (goal->exposed == expr) return goal->head;
        MgTm *t = theorem_answer(goal, ctx, first);
        if (!t) return NULL;
        goal->exposed = expr;
        return goal->head = authored_whnf(c, ctx, t);
    }
    case MI_CONSEQUENT: {
        MgTm *t = theorem_with(goal, ctx, first, MG_TM_IMP);
        return t ? t->x : NULL;
    }
    case MI_OPEN_TERM: {
        MgTm *t = theorem_with(goal, ctx, first, MG_TM_ALL);
        MgTm *x = t ? term_operand(goal, ctx, second) : NULL;
        return x ? mg_tm_instantiate(c, t->f, 0, x) : NULL;
    }
    case MI_OPEN_TYPE: {
        MgTp *a = type_operand(goal, ctx, first);
        MgTm *t = a ? theorem_with(goal, ctx, second, MG_TM_TALL) : NULL;
        return t ? mg_tm_tinstantiate(c, t->f, 0, a) : NULL;
    }
    case MI_CHECK_TYPE: {
        MgTp *a = type_operand(goal, ctx, first);
        MgTp *b = a ? type_operand(goal, ctx, second) : NULL;
        if (!b) return NULL;
        if (a != b) return lazy_refuse(c, pf->tag == MG_PF_PLAM ?
            "discharged hypothesis is not a proposition" : "term argument has the wrong type");
        return theorem_answer(goal, ctx, proof_arg(p, expr, 2));
    }
    case MI_CHECK_CONVERSION: {
        /* Inspect the major premise before demanding the argument. */
        MgTm *domain = term_operand(goal, ctx, second);
        MgTm *arg = domain ? theorem_answer(goal, ctx, first) : NULL;
        bool same = false;
        if (!arg || mg_conv_scoped(c, ctx, arg, domain, &same) != MG_OK) return NULL;
        if (!same) return lazy_refuse(c, "premise judgment does not match the rule");
        return theorem_answer(goal, ctx, proof_arg(p, expr, 2));
    }
    case MI_CLOSED:
        if (ctx->terms || ctx->hyps)
            return lazy_refuse(c, "type generalization needs empty term and hypothesis contexts");
        return theorem_answer(goal, ctx, first);
    case MI_DISCHARGE: {
        MgTm *t = term_operand(goal, ctx, first);
        MgTmList *hyps = t ? mg_tmlist_cons(s, t, ctx->hyps) : NULL;
        MgTm *body = hyps ? theorem_below(goal, mg_ctx(s, ctx->depth, ctx->terms, hyps), p, second) : NULL;
        return body ? mg_tm_imp(s, t, body) : NULL;
    }
    case MI_GENERALIZE: {
        MgTp *a = type_operand(goal, ctx, first);
        MgTpList *terms = a ? mg_tplist_cons(s, a, ctx->terms) : NULL;
        MgTmList *hyps = terms && ctx->hyps ? mg_tmlist_shift1(c, ctx->hyps) : NULL;
        if (!terms || (ctx->hyps && !hyps)) return NULL;
        MgTm *body = theorem_below(goal, mg_ctx(s, ctx->depth, terms, hyps), p, second);
        return body ? mg_tm_all(s, a, body) : NULL;
    }
    case MI_GENERALIZE_TYPE: {
        if (ctx->depth == UINT32_MAX) { mg_fail(c, MG_CAPACITY, "type depth"); return NULL; }
        if (ctx->terms || ctx->hyps) return lazy_refuse(c, "type generalization over an open context");
        MgTm *body = theorem_below(goal, mg_ctx(s, ctx->depth+1, NULL, NULL), p, first);
        return body ? mg_tm_tall(s, body) : NULL;
    }
    default: return lazy_refuse(c, "theorem operation");
    }
}
