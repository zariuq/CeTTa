/* Interpret HOL's sequent algebra over the kernel's interned terms.
 * The derived hypotheses and conclusion are explicit in the program.
 * Authority is the join of all input authorities, even when a hypothesis
 * is discharged or a substitution erases the occurrence that used it. */

static const CettaProofQuestion hol_questions[HR_COUNT] = {
    [HR_REFL]={"derive","Refl",{"T"},'R'},
    [HR_TRANS]={"derive","Trans",{"P","Q"},'R'},
    [HR_MK_COMB]={"derive","MkComb",{"P","Q"},'R'},
    [HR_ABS]={"derive","Abs",{"T","P"},'R'},
    [HR_BETA]={"derive","Beta",{"T"},'R'},
    [HR_ASSUME]={"derive","Assume",{"T"},'R'},
    [HR_EQ_MP]={"derive","EqMp",{"P","Q"},'R'},
    [HR_DEDUCT_ANTISYM_RULE]={"derive","Deduct",{"P","Q"},'R'},
    [HR_INST]={"derive","Inst",{"Theta","P"},'R'},
    [HR_INST_TYPE]={"derive","InstType",{"Theta","P"},'R'}
};

enum {
    HS_T=PROOF_OPERATIONS, HS_P, HS_Q, HS_THETA, HS_REQUIRE, HS_SEQUENT, HS_HYPS, HS_EMPTY,
    HS_SINGLETON, HS_UNION, HS_REMOVE, HS_IMAGE, HS_CONCLUSION, HS_LEFT, HS_RIGHT,
    HS_EQUAL, HS_APP, HS_LAMBDA, HS_MAP, HS_FN, HS_ARG, HS_BINDER, HS_BODY,
    HS_SUBST, HS_INST, HS_BOOLEAN, HS_VAR, HS_EQUATION, HS_ALPHA, HS_IDENTICAL,
    HS_APPLICABLE, HS_FRESH, HS_TYPED
};
static const CettaProofOperation hol_operations[] = {
    [HS_T]={"T","T"}, [HS_P]={"P","P"}, [HS_Q]={"Q","P"}, [HS_THETA]={"Theta","S"},
    [HS_REQUIRE]={"Require","RBR"}, [HS_SEQUENT]={"Sequent","RHT"}, [HS_HYPS]={"Hypotheses","HP"},
    [HS_EMPTY]={"NoHyps","H"}, [HS_SINGLETON]={"Singleton","HT"}, [HS_UNION]={"Union","HHH"},
    [HS_REMOVE]={"Remove","HTH"}, [HS_IMAGE]={"Image","HH(T->T)"},
    [HS_CONCLUSION]={"Conclusion","TP"}, [HS_LEFT]={"Left","TP"}, [HS_RIGHT]={"Right","TP"},
    [HS_EQUAL]={"Equal","TTT"}, [HS_APP]={"App","TTT"}, [HS_LAMBDA]={"Lambda","TTT"},
    [HS_MAP]={"MapSides","TP(T->T)"}, [HS_FN]={"Function","TT"}, [HS_ARG]={"Argument","TT"},
    [HS_BINDER]={"Binder","TT"}, [HS_BODY]={"Body","TT"},
    [HS_SUBST]={"Substitute","TST"}, [HS_INST]={"SubstituteType","TST"},
    [HS_BOOLEAN]={"Boolean","BT"}, [HS_VAR]={"Variable","BT"}, [HS_EQUATION]={"Equation","BP"},
    [HS_ALPHA]={"Alpha","BTT"}, [HS_IDENTICAL]={"Identical","BTT"},
    [HS_APPLICABLE]={"Applicable","BTT"}, [HS_FRESH]={"Fresh","BTH"}, [HS_TYPED]={"Typed","BS"}
};

const CettaProofLanguage hol_inferences = {
    hol_questions, HR_COUNT, hol_operations, sizeof hol_operations / sizeof *hol_operations
};

typedef struct {
    HolKernel *kernel;
    const CettaProofProgram *program;
    HolInference inference;
    HolTerm *term;
    HolThm *first, *second;
    const void *pairs;
    size_t count;
} Inference;

static HolThm *premise(Inference *i, uint32_t ref) {
    return proof_op(i->program, ref) == HS_P ? i->first : i->second;
}

static HolReason equation_reason(HolInference rule) {
    switch (rule) {
    case HR_MK_COMB: return HOL_R_MK_COMB_NOT_EQS;
    case HR_EQ_MP: return HOL_R_EQ_MP;
    case HR_ABS: return HOL_R_ABS_NOT_VAR_OR_EQ;
    default: return HOL_R_TRANS;
    }
}

static HolTerm *interpret_term(Inference *i, uint32_t expr, HolTerm *bound) {
    HolKernel *k = i->kernel;
    const CettaProofProgram *p = i->program;
    unsigned op = proof_op(p, expr);
    if (op == PROOF_VARIABLE) return bound;
    if (op == HS_T) return i->term;
    uint32_t left = proof_arg(p, expr, 0);
    if (op == HS_CONCLUSION || op == HS_LEFT || op == HS_RIGHT || op == HS_MAP) {
        HolThm *th = premise(i, left);
        if (!th) return NULL;
        if (op == HS_CONCLUSION) return th->concl;
        if (!hk_tm_is_eq(k, th->concl))
            return hk_fail(k, HOL_REFUSED, equation_reason(i->inference));
        HolTerm *lhs = hk_eq_lhs(th->concl), *rhs = hk_eq_rhs(th->concl);
        if (op == HS_LEFT) return lhs;
        if (op == HS_RIGHT) return rhs;
        uint32_t body = proof_arg(p, proof_arg(p, expr, 1), 0);
        HolTerm *a = interpret_term(i, body, lhs);
        HolTerm *b = a ? interpret_term(i, body, rhs) : NULL;
        return b ? hk_tm_eq(k, a, b) : NULL;
    }
    if (op == HS_SUBST || op == HS_INST) {
        HolTerm *t = interpret_term(i, proof_arg(p, expr, 1), bound);
        if (!t || !i->count) return t;
        if (op == HS_INST && i->inference == HR_INST_TYPE)
            return hk_inst(k, i->pairs, i->count, t);
        if (op == HS_SUBST && i->inference == HR_INST) {
            VsubstCtx m = {i->pairs, i->count};
            return map_vsubst(k, &m, t);
        }
        return NULL;
    }
    HolTerm *x = interpret_term(i, left, bound);
    if (!x) return NULL;
    switch (op) {
    case HS_FN: case HS_ARG:
        if (x->kind != HOL_TM_COMB) return hk_fail(k, HOL_REFUSED, HOL_R_BETA);
        return op == HS_FN ? x->u.node.l : x->u.node.r;
    case HS_BINDER: case HS_BODY:
        if (x->kind != HOL_TM_ABS) return hk_fail(k, HOL_REFUSED, HOL_R_BETA);
        return op == HS_BINDER ? x->u.node.l : x->u.node.r;
    case HS_APP: case HS_LAMBDA: case HS_EQUAL: {
        HolTerm *y = interpret_term(i, proof_arg(p, expr, 1), bound);
        if (!y) return NULL;
        if (op == HS_APP) return hk_tm_comb(k, x, y);
        return op == HS_EQUAL ? hk_tm_eq(k, x, y) : hk_tm_abs(k, x, y);
    }
    default: return NULL;
    }
}

typedef struct { Inference *inference; uint32_t body; } HolFunction;

static HolTerm *apply_side(HolKernel *k, void *ctx, HolTerm *x) {
    (void)k;
    HolFunction *fn = ctx;
    return interpret_term(fn->inference, fn->body, x);
}

typedef struct {
    HolTerm **terms;
    size_t count;
    size_t owned;
} Context;

static void release_context(HolKernel *k, Context *h) {
    if (h->owned) hk_dealloc(k, h->terms, h->owned * sizeof(HolTerm *));
    *h = (Context){0};
}

static bool allocate_context(HolKernel *k, Context *h, size_t count) {
    if (!count) return true;
    if (count > UINT32_MAX || count > SIZE_MAX / sizeof(HolTerm *)) {
        hk_fail(k, HOL_LIMIT, HOL_R_STREAM_LIMIT);
        return false;
    }
    h->terms = hk_alloc(k, count * sizeof(HolTerm *));
    if (h->terms) h->owned = count;
    return h->terms != NULL;
}

static bool interpret_hyps(Inference *i, uint32_t expr, Context *out) {
    HolKernel *k = i->kernel;
    const CettaProofProgram *p = i->program;
    unsigned op = proof_op(p, expr);
    if (op == HS_EMPTY) return true;
    uint32_t left = proof_arg(p, expr, 0);
    if (op == HS_HYPS) {
        HolThm *th = premise(i, left);
        if (!th) return false;
        *out = (Context){th->hyps, th->nhyps, 0};
        return true;
    }
    if (op == HS_SINGLETON) {
        HolTerm *x = interpret_term(i, left, NULL);
        if (!x || !allocate_context(k, out, 1)) return false;
        out->terms[0] = x;
        out->count = 1;
        return true;
    }
    Context a = {0}, b = {0};
    uint32_t right = proof_arg(p, expr, 1);
    bool ok = false;
    if (op == HS_UNION) {
        ok = interpret_hyps(i, left, &a) && interpret_hyps(i, right, &b) &&
            allocate_context(k, out, a.count + b.count) &&
            !term_union(k, a.terms, a.count, b.terms, b.count, out->terms, &out->count);
    } else if (op == HS_REMOVE) {
        HolTerm *x = interpret_term(i, left, NULL);
        ok = x && interpret_hyps(i, right, &a) && allocate_context(k, out, a.count) &&
            !term_remove(k, x, a.terms, a.count, out->terms, &out->count);
    } else if (op == HS_IMAGE) {
        HolFunction fn = {i, proof_arg(p, right, 0)};
        ok = interpret_hyps(i, left, &a) &&
            !term_image(k, apply_side, &fn, a.terms, a.count, &out->terms, &out->count, &out->owned);
    }
    release_context(k, &a);
    release_context(k, &b);
    return ok;
}

static bool holds(Inference *i, uint32_t expr) {
    HolKernel *k = i->kernel;
    const CettaProofProgram *p = i->program;
    unsigned op = proof_op(p, expr);
    uint32_t left = proof_arg(p, expr, 0);
    if (op == HS_TYPED) return i->inference == HR_INST && hk_vsubst_check(k, i->pairs, i->count) == 0;
    if (op == HS_EQUATION) {
        HolThm *th = premise(i, left);
        if (th && hk_tm_is_eq(k, th->concl)) return true;
        hk_fail(k, HOL_REFUSED, equation_reason(i->inference));
        return false;
    }
    HolTerm *x = interpret_term(i, left, NULL);
    if (!x) return false;
    HolReason why;
    if (op == HS_FRESH) {
        Context h = {0};
        bool ok = interpret_hyps(i, proof_arg(p, expr, 1), &h);
        for (size_t j = 0; ok && j < h.count; ++j) ok = !hk_vfree_in(k, x, h.terms[j]);
        release_context(k, &h);
        if (ok) return true;
        why = HOL_R_ABS_FREE_IN_HYP;
    } else if (op == HS_BOOLEAN) {
        if (x->type == k->bool_ty) return true;
        why = HOL_R_ASSUME_NOT_BOOL;
    } else if (op == HS_VAR) {
        if (x->kind == HOL_TM_VAR) return true;
        why = HOL_R_ABS_NOT_VAR_OR_EQ;
    } else {
        HolTerm *y = interpret_term(i, proof_arg(p, expr, 1), NULL);
        if (!y) return false;
        if (op == HS_IDENTICAL) {
            if (x == y) return true;
            why = HOL_R_BETA;
        } else if (op == HS_APPLICABLE) {
            if (hk_ty_is_fun(k, x->type) && x->type->args[0] == y->type) return true;
            why = HOL_R_MK_COMB_RULE_TYPES;
        } else {
            int order;
            if (hk_alphaorder(k, x, y, &order) < 0) return false;
            if (order == 0) return true;
            why = equation_reason(i->inference);
        }
    }
    hk_fail(k, HOL_REFUSED, why);
    return false;
}

static HolThm *interpret_sequent(Inference *i) {
    HolKernel *k = i->kernel;
    const CettaProofProgram *p = i->program;
    uint32_t expr = p->answers[i->inference];
    HolDecl *anchor = i->term ? i->term->anchor : NULL;
    if (i->first && join_or_fail(k, anchor, i->first->anchor, &anchor)) return NULL;
    if (i->second && join_or_fail(k, anchor, i->second->anchor, &anchor)) return NULL;
    while (proof_op(p, expr) == HS_REQUIRE) {
        if (!holds(i, proof_arg(p, expr, 0))) return NULL;
        expr = proof_arg(p, expr, 1);
    }
    if (proof_op(p, expr) != HS_SEQUENT) return NULL;
    for (size_t j = 0; j < i->count; ++j) {
        HolDecl *key, *value;
        if (i->inference == HR_INST) {
            const HolTmPair *items = i->pairs;
            key = items[j].x->anchor;
            value = items[j].t->anchor;
        } else {
            const HolTyPair *items = i->pairs;
            key = items[j].key->anchor;
            value = items[j].repl->anchor;
        }
        if (join_or_fail(k, anchor, value, &anchor) || join_or_fail(k, anchor, key, &anchor)) return NULL;
    }
    Context h = {0};
    HolThm *th = NULL;
    if (interpret_hyps(i, proof_arg(p, expr, 0), &h)) {
        HolTerm *concl = interpret_term(i, proof_arg(p, expr, 1), NULL);
        if (concl && i->second && i->inference != HR_DEDUCT_ANTISYM_RULE &&
            join_or_fail(k, anchor, concl->anchor, &anchor)) concl = NULL;
        if (concl && concl->type == k->bool_ty) {
            HolDeps *deps = hk_deps_union(k, i->first ? i->first->deps : NULL,
                                          i->second ? i->second->deps : NULL);
            if (!HOL_ERR(k)) th = hk_thm_make(k, h.terms, (uint32_t)h.count, concl, deps, anchor);
        }
    }
    release_context(k, &h);
    return th;
}

static HolThm *infer_sequent(Inference *i) {
    if (i->program) return interpret_sequent(i);
    HolKernel *k = i->kernel;
    switch (i->inference) {
    case HR_REFL: return hk_REFL_native(k, i->term);
    case HR_TRANS: return hk_TRANS_native(k, i->first, i->second);
    case HR_MK_COMB: return hk_MK_COMB_native(k, i->first, i->second);
    case HR_ABS: return hk_ABS_native(k, i->term, i->first);
    case HR_BETA: return hk_BETA_native(k, i->term);
    case HR_ASSUME: return hk_ASSUME_native(k, i->term);
    case HR_EQ_MP: return hk_EQ_MP_native(k, i->first, i->second);
    case HR_DEDUCT_ANTISYM_RULE: return hk_DEDUCT_ANTISYM_RULE_native(k, i->first, i->second);
    case HR_INST: return hk_INST_native(k, i->pairs, i->count, i->first);
    case HR_INST_TYPE: return hk_INST_TYPE_native(k, i->pairs, i->count, i->first);
    default: return NULL;
    }
}

static HolThm *hol_derive(HolKernel *k, HolInference inference, HolTerm *t, HolThm *p, HolThm *q,
                          const void *pairs, size_t count) {
    Inference i = {k, k->procedure, inference, t, p, q, pairs, count};
    uint64_t initial_fuel = k->fuel;
    uint32_t initial_tick = k->tick;
    HolThm *first = infer_sequent(&i);
    if (!first && !HOL_ERR(k)) return hk_fail(k, HOL_DISAGREEMENT, HOL_R_STREAM_VALUE);
    if (!k->compare_proofs) return first;

    HolStatus status = k->status;
    HolReason why = k->reason;
    uint64_t left = k->fuel;
    uint32_t tick = k->tick;
    hk_clear(k);
    k->fuel = initial_fuel;
    k->tick = initial_tick;
    i.program = k->peer;
    HolThm *second = infer_sequent(&i);
    /* hk_thm_make interns the full sequent, its axiom events and anchor.
     * Live pointer equality here includes that information. */
    bool covered = hol_diff_covered(status, k->status);
    if (!covered && hol_diff_is_resource(k->status)) return NULL;
    bool different = covered && hol_diff_differs(first != second || status != k->status || why != k->reason);
    k->fuel = left;
    k->tick = tick;
    k->status = status;
    k->reason = why;
    if (!different) return first;
    k->disagreement = true;
    k->status = HOL_DISAGREEMENT;
    k->reason = HOL_R_STREAM_VALUE;
    return NULL;
}
