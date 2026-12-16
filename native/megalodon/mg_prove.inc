/* Operations on proof judgments. The recursive requests share the same
 * memo indexed by proof and context. Only an elimination asks for a head. */
typedef struct {
    LazyRun *run;
    MgPf *proof;
    uint32_t exposed;
    MgTm *head;
} ProofQuestion;

static MgTm *lazy_infer(LazyRun *, MgCtx *, MgPf *, uint64_t *);
static MgTm *proof_answer(ProofQuestion *, MgCtx *, uint32_t);

static MgTp *proof_type(ProofQuestion *goal, MgCtx *ctx, uint32_t expr) {
    MgCheck *c = goal->run->c;
    const CettaProofProgram *p = c->procedure;
    switch (proof_op(p, expr)) {
    case MI_PROP: return ST(c)->tp_prop;
    case MI_A: return goal->proof->tp;
    case MI_TYPE_OF: {
        MgTm *t = proof_answer(goal, ctx, proof_arg(p, expr, 0));
        return t ? mg_infer(c, ctx->depth, ctx->terms, t) : NULL;
    }
    case MI_PLAIN: {
        MgTp *a = proof_type(goal, ctx, proof_arg(p, expr, 0));
        if (a && mg_tp_plain_wf(a, ctx->depth)) return a;
        lazy_refuse(c, goal->proof->tag == MG_PF_TPAP ?
                    "ill-formed type argument" : "ill-formed quantifier type");
        return NULL;
    }
    case MI_DOMAIN_OF: {
        MgTm *family = proof_answer(goal, ctx, proof_arg(p, expr, 0));
        return family && family->tag == MG_TM_ALL ? family->tp : NULL;
    }
    default: return NULL;
    }
}

static MgTm *proof_answer(ProofQuestion *goal, MgCtx *ctx, uint32_t expr) {
    MgCheck *c = goal->run->c;
    MgStore *s = ST(c);
    MgPf *pf = goal->proof;
    const CettaProofProgram *p = c->procedure;
    unsigned op = proof_op(p, expr);
    switch (op) {
    case MI_X: return pf->t;
    case MI_MISSING: return lazy_refuse(c, "automation placeholder is not a proof");
    case MI_HYP: {
        MgTm *t = tmlist_nth(ctx->hyps, pf->n);
        return t ? t : lazy_refuse(c, "no such hypothesis");
    }
    case MI_CITE: {
        const MgDecl *d = mg_env_lookup(c, pf->n, MG_NS_KNOWN);
        return d ? d->prop : lazy_refuse(c, "unknown proposition");
    }
    }

    uint32_t first = proof_arg(p, expr, 0);
    if (op == MI_JUDGMENT) {
        MgPf *child = NULL;
        switch (proof_op(p, first)) {
        case MI_P: child = pf->p; break;
        case MI_Q: child = pf->q; break;
        case MI_R:
            if (proof_op(p, proof_arg(p, first, 0)) == PROOF_VARIABLE) child = pf->p;
            break;
        }
        uint64_t address = 0;
        return child ? lazy_infer(goal->run, ctx, child, &address) : NULL;
    }
    if (op == MI_HEAD) {
        if (goal->exposed == expr) return goal->head;
        MgTm *q = proof_answer(goal, ctx, first);
        if (!q) return NULL;
        goal->exposed = expr;
        goal->head = authored_whnf(c, ctx, q);
        return goal->head;
    }
    if (op == MI_CLOSED) {
        if (ctx->terms || ctx->hyps)
            return lazy_refuse(c, "type generalization needs empty term and hypothesis contexts");
        return proof_answer(goal, ctx, first);
    }
    if (op == MI_GENERALIZE_TYPE) {
        if (ctx->depth == UINT32_MAX) { mg_fail(c, MG_CAPACITY, "type depth"); return NULL; }
        MgCtx *inner = mg_ctx(s, ctx->depth+1, NULL, NULL);
        MgTm *body = inner ? proof_answer(goal, inner, proof_arg(p, first, 0)) : NULL;
        return body ? mg_tm_tall(s, body) : NULL;
    }
    if (op == MI_GENERALIZE || op == MI_OPEN_TYPE || op == MI_CHECK_TYPE) {
        MgTp *a = proof_type(goal, ctx, first);
        if (!a) return NULL;
        uint32_t second = proof_arg(p, expr, 1);
        if (op == MI_CHECK_TYPE) {
            MgTp *b = proof_type(goal, ctx, second);
            if (!b) return NULL;
            if (a != b) return lazy_refuse(c, pf->tag == MG_PF_PLAM ?
                "discharged hypothesis is not a proposition" : "term argument has the wrong type");
            return proof_answer(goal, ctx, proof_arg(p, expr, 2));
        }
        if (op == MI_OPEN_TYPE) {
            MgTm *body = proof_answer(goal, ctx, second);
            return body ? mg_tm_tinstantiate(c, body, 0, a) : NULL;
        }
        MgTpList *terms = mg_tplist_cons(s, a, ctx->terms);
        MgTmList *hyps = ctx->hyps ? mg_tmlist_shift1(c, ctx->hyps) : NULL;
        MgCtx *inner = terms && (!ctx->hyps || hyps) ? mg_ctx(s, ctx->depth, terms, hyps) : NULL;
        MgTm *body = inner ? proof_answer(goal, inner, proof_arg(p, second, 0)) : NULL;
        return body ? mg_tm_all(s, a, body) : NULL;
    }
    if (op == MI_CHECK_CONVERSION) {
        /* Inspect the major premise before demanding the argument. */
        MgTm *domain = proof_answer(goal, ctx, proof_arg(p, expr, 1));
        MgTm *arg = domain ? proof_answer(goal, ctx, first) : NULL;
        bool same = false;
        if (!arg || mg_conv_scoped(c, ctx, arg, domain, &same) != MG_OK) return NULL;
        if (!same) return lazy_refuse(c, "premise judgment does not match the rule");
        return proof_answer(goal, ctx, proof_arg(p, expr, 2));
    }

    MgTm *a = proof_answer(goal, ctx, first);
    if (!a) return NULL;
    switch (op) {
    case MI_FORALL:
        return a->tag == MG_TM_ALL ? a : lazy_refuse(c, "term application needs a quantified premise");
    case MI_IMPLICATION:
        return a->tag == MG_TM_IMP ? a : lazy_refuse(c, "proof application needs an implication premise");
    case MI_UNIVERSAL:
        return a->tag == MG_TM_TALL ? a : lazy_refuse(c, "type application needs a type-quantified premise");
    case MI_BODY_OF: case MI_ANTECEDENT: return a->f;
    case MI_CONSEQUENT: return a->x;
    case MI_OPEN_TERM: {
        MgTm *v = proof_answer(goal, ctx, proof_arg(p, expr, 1));
        return v ? mg_tm_instantiate(c, a, 0, v) : NULL;
    }
    case MI_DISCHARGE: {
        MgTmList *hyps = mg_tmlist_cons(s, a, ctx->hyps);
        MgCtx *inner = hyps ? mg_ctx(s, ctx->depth, ctx->terms, hyps) : NULL;
        uint32_t scope = proof_arg(p, expr, 1);
        MgTm *body = inner ? proof_answer(goal, inner, proof_arg(p, scope, 0)) : NULL;
        return body ? mg_tm_imp(s, a, body) : NULL;
    }
    default: return NULL;
    }
}
