/* Interpret the two authored procedures on the MMB reader's occurrences.
 * A scope holds the pointer returned by its read. Never rebuild a term
 * when checking identity, or confuse an obligation with an equality. */

enum {
    Q_TERM, Q_TERM_SAVE, Q_THM, Q_THM_SAVE, Q_DUMMY, Q_HYP, Q_REF, Q_CONV_REF,
    Q_SAVE, Q_SORRY, Q_CONV, Q_REFL, Q_SYMM, Q_CONG, Q_UNFOLD, Q_CUT, Q_CONV_SAVE,
    Q_U_TERM, Q_U_TERM_SAVE, Q_U_REF, Q_U_DUMMY, Q_U_PROOF, Q_U_HYP, Q_COUNT
};

#define PROVE_OP(name) {"prove", name, {NULL}, 'A'}
#define UNIFY_OP(name) {"unify", name, {NULL}, 'A'}
static const CettaProofQuestion commands[Q_COUNT] = {
    [Q_TERM]=PROVE_OP("Term"), [Q_TERM_SAVE]=PROVE_OP("TermSave"),
    [Q_THM]=PROVE_OP("Thm"), [Q_THM_SAVE]=PROVE_OP("ThmSave"),
    [Q_DUMMY]=PROVE_OP("Dummy"), [Q_HYP]=PROVE_OP("Hyp"), [Q_REF]=PROVE_OP("Ref"),
    [Q_CONV_REF]=PROVE_OP("ConvRef"), [Q_SAVE]=PROVE_OP("Save"), [Q_SORRY]=PROVE_OP("Sorry"),
    [Q_CONV]=PROVE_OP("Conv"), [Q_REFL]=PROVE_OP("Refl"), [Q_SYMM]=PROVE_OP("Symm"),
    [Q_CONG]=PROVE_OP("Cong"), [Q_UNFOLD]=PROVE_OP("Unfold"),
    [Q_CUT]=PROVE_OP("ConvCut"), [Q_CONV_SAVE]=PROVE_OP("ConvSave"),
    [Q_U_TERM]=UNIFY_OP("UTerm"), [Q_U_TERM_SAVE]=UNIFY_OP("UTermSave"),
    [Q_U_REF]=UNIFY_OP("URef"), [Q_U_DUMMY]=UNIFY_OP("UDummy"),
    [Q_U_PROOF]=UNIFY_OP("UProof"), [Q_U_HYP]=UNIFY_OP("UHyp")
};
#undef PROVE_OP
#undef UNIFY_OP

enum {
    SEQUENCE = PROOF_OPERATIONS, IN_THM, IN_DEF,
    READ_EXPR, READ_GOAL, READ_PROOF, READ_EQUALITY, READ_TARGET, READ_HYP,
    INSTANTIATE, MAKE_TERM, FRESH,
    RECALL, REMEMBER, REFUSE, EXHAUSTED,
    PUSH_EXPR, PUSH_GOAL, PUSH_PROOF, PUSH_EQUALITY, KEEP_EXPR, KEEP_PROOF,
    ASSUME, PROVABLE, SAME_REF, HAS_HEAD, FIELDS, SAVE_PART, BOUND_SORT, APART,
    BIND_DUMMY, TARGET,
    KEEP_EQUALITY, STORED, IDENTICAL, SAME_HEAD, COMPARE_FIELDS, MATCH_BODY
};

static const CettaProofOperation actions[] = {
    [SEQUENCE]={"Then","AAA"}, [IN_THM]={"InTheorem","AA"}, [IN_DEF]={"InDefinition","AA"},
    [READ_EXPR]={"ReadExpr","Aa"}, [READ_GOAL]={"ReadGoal","Aa"},
    [READ_PROOF]={"ReadProof","Aa"}, [READ_EQUALITY]={"ReadEquality","Aa"},
    [READ_TARGET]={"ReadTarget","Aa"}, [READ_HYP]={"ReadHyp","Aa"},
    [INSTANTIATE]={"Instantiate","Aa"}, [MAKE_TERM]={"MakeTerm","Aa"}, [FRESH]={"Fresh","Aa"},
    [RECALL]={"Recall","A"}, [REMEMBER]={"Remember","A"},
    [REFUSE]={"Refuse","A"}, [EXHAUSTED]={"Exhausted","A"},
    [PUSH_EXPR]={"PushExpr","AE"}, [PUSH_GOAL]={"PushGoal","AE"},
    [PUSH_PROOF]={"PushProof","AE"}, [PUSH_EQUALITY]={"PushEquality","AE"},
    [KEEP_EXPR]={"KeepExpr","AE"}, [KEEP_PROOF]={"KeepProof","AE"},
    [ASSUME]={"Assume","AE"}, [PROVABLE]={"Provable","AE"},
    [SAME_REF]={"SameReference","AE"}, [HAS_HEAD]={"HasHead","AE"},
    [FIELDS]={"Fields","AE"}, [SAVE_PART]={"SavePart","AE"},
    [BOUND_SORT]={"BoundSort","AE"}, [APART]={"Apart","AE"}, [BIND_DUMMY]={"BindDummy","AE"},
    [TARGET]={"Target","AE"}, [KEEP_EQUALITY]={"KeepEquality","AEE"}, [STORED]={"Stored","AEE"},
    [IDENTICAL]={"Identical","AEE"}, [SAME_HEAD]={"SameHead","AEE"},
    [COMPARE_FIELDS]={"CompareFields","AEE"}, [MATCH_BODY]={"MatchBody","AEE"}
};

const CettaProofLanguage mm0_instructions = {
    commands, Q_COUNT, actions, sizeof actions / sizeof *actions, 'E'
};

typedef struct BoundExpr {
    MbExpr *value;
    const struct BoundExpr *previous;
} BoundExpr;

static MbExpr *resolve(const CettaProofProgram *p, const BoundExpr *env, uint32_t variable) {
    if (proof_op(p, variable) != PROOF_VARIABLE) return NULL;
    uint32_t i = proof_index(p, variable);
    while (env && i--) env = env->previous;
    return env ? env->value : NULL;
}

static bool perform(Mmb *v, ProofMode mode, uint32_t index, uint32_t action, const BoundExpr *env) {
    const CettaProofProgram *p = v->program;
    unsigned op = proof_op(p, action);
    if (op == SEQUENCE)
        return perform(v, mode, index, proof_arg(p, action, 0), env) &&
               perform(v, mode, index, proof_arg(p, action, 1), env);
    if (op == IN_THM || op == IN_DEF) {
        if (op == IN_THM) ENSURE(mode == MODE_THM, "invalid opcode in def");
        else ENSURE(mode == MODE_DEF, "Dummy command not allowed in theorem statements");
        return perform(v, mode, index, proof_arg(p, action, 0), env);
    }
    MbExpr *x = NULL;
    if (op >= READ_EXPR && op <= FRESH) {
        switch (op) {
        case READ_EXPR: CHECK(pop_as(v, SLOT_EXPR, &x)); break;
        case READ_PROOF: CHECK(pop_as(v, SLOT_PROOF, &x)); break;
        case READ_GOAL: CHECK(pop_as(v, SLOT_CO_CONV, &x)); break;
        case READ_EQUALITY: CHECK(pop_as(v, SLOT_CONV, &x)); break;
        case READ_TARGET:
            ENSURE(v->usp, "unify stack underflow");
            x = v->ustack[--v->usp];
            break;
        case READ_HYP:
            ENSURE(v->hsp, "hypothesis stack underflow");
            x = v->hyps[--v->hsp];
            break;
        case MAKE_TERM: CHECK(proof_term(v, mode, index, &x)); break;
        case INSTANTIATE: CHECK(proof_thm(v, mode, index, &x)); break;
        case FRESH: CHECK(fresh_binder(v, index, &x)); break;
        default: return fail(v, MM0_UNSUPPORTED, "unknown read");
        }
        BoundExpr local = {x, env};
        uint32_t scope = proof_arg(p, action, 0);
        return perform(v, mode, index, proof_arg(p, scope, 0), &local);
    }
    switch (op) {
    case RECALL:
        ENSURE(index < v->hp && SLOT_TAG(v->heap[index]) != SLOT_CONV, "bad ref step");
        return push(v, v->heap[index]);
    case REMEMBER: return remember(v);
    case REFUSE: return fail(v, MM0_REFUSED, "proof uses Sorry");
    case EXHAUSTED:
        ENSURE(!v->usp, "unfinished unify stack");
        return true;
    }
    x = resolve(p, env, proof_arg(p, action, 0));
    if (!x) return fail(v, MM0_UNSUPPORTED, "unbound operand");
    switch (op) {
    case PUSH_EXPR: return push(v, slot(x, SLOT_EXPR));
    case PUSH_GOAL: return push(v, slot(x, SLOT_CO_CONV));
    case PUSH_PROOF: return push(v, slot(x, SLOT_PROOF));
    case PUSH_EQUALITY: return push(v, slot(x, SLOT_CONV));
    case KEEP_EXPR: return push_heap(v, slot(x, SLOT_EXPR));
    case KEEP_PROOF: return push_heap(v, slot(x, SLOT_PROOF));
    case PROVABLE:
        ENSURE(v->sorts[MMB_TYPE_SORT(x->type)] & MM0_SORT_PROVABLE, "hypothesis should have provable sort");
        return true;
    case ASSUME: return push_hypothesis(v, x);
    case SAME_REF:
        ENSURE(index < v->uhp, "bad ref step");
        ENSURE((MbExpr *)(v->uheap[index] & ~UHEAP_SAVED) == x, "unify failure at ref");
        return true;
    case HAS_HEAD:
        ENSURE(x->app && x->id == index, "unify failure at term");
        return true;
    case FIELDS:
        for (size_t j = x->nargs; j-- > 0;) CHECK(push_ustack(v, x->args[j]));
        return true;
    case SAVE_PART: return push_uheap(v, (uintptr_t)x | UHEAP_SAVED);
    case BOUND_SORT:
        ENSURE(!x->app && (x->type >> 56) == (0x80u | index), "unify failure at dummy");
        return true;
    case APART:
        for (size_t j = 0; j < v->uhp; ++j) {
            if (v->uheap[j] & UHEAP_SAVED) continue;
            const MbExpr *other = (MbExpr *)v->uheap[j];
            ENSURE(!(other->type & x->type & MMB_TYPE_DEPS_MASK), "dummy disjoint variable violation");
        }
        return true;
    case BIND_DUMMY: return push_uheap(v, (uintptr_t)x);
    case TARGET: return push_ustack(v, x);
    }
    MbExpr *y = resolve(p, env, proof_arg(p, action, 1));
    if (!y) return fail(v, MM0_UNSUPPORTED, "unbound operand");
    switch (op) {
    case KEEP_EQUALITY: return save_equality(v, x, y);
    case STORED: {
        ENSURE(index < v->hp && SLOT_TAG(v->heap[index]) == SLOT_CONV, "bad ref step");
        const MbConv *e = SLOT_PTR(v->heap[index]);
        ENSURE(e->e1 == x && e->e2 == y, "ConvRef unify error");
        return true;
    }
    case IDENTICAL:
        ENSURE(x == y, "Refl unify failure");
        return true;
    case SAME_HEAD:
        ENSURE(x->app && y->app && x->id == y->id, "Cong unify error");
        return true;
    case COMPARE_FIELDS: return compare_fields(v, x, y);
    case MATCH_BODY: return match_body(v, x, y);
    default: return fail(v, MM0_UNSUPPORTED, "unknown instruction");
    }
}

static bool interpret_proof(Mmb *v, ProofMode mode, MmbCmd cmd) {
    unsigned code;
    switch (cmd.op) {
    case MMB_PROOF_REF:
        ENSURE(cmd.data < v->hp, "bad ref step");
        code = SLOT_TAG(v->heap[cmd.data]) == SLOT_CONV ? Q_CONV_REF : Q_REF;
        break;
    case MMB_PROOF_DUMMY: code = Q_DUMMY; break;
    case MMB_PROOF_TERM: code = Q_TERM; break;
    case MMB_PROOF_TERM_SAVE: code = Q_TERM_SAVE; break;
    case MMB_PROOF_THM: code = Q_THM; break;
    case MMB_PROOF_THM_SAVE: code = Q_THM_SAVE; break;
    case MMB_PROOF_HYP: code = Q_HYP; break;
    case MMB_PROOF_CONV: code = Q_CONV; break;
    case MMB_PROOF_REFL: code = Q_REFL; break;
    case MMB_PROOF_SYMM: code = Q_SYMM; break;
    case MMB_PROOF_CONG: code = Q_CONG; break;
    case MMB_PROOF_UNFOLD: code = Q_UNFOLD; break;
    case MMB_PROOF_CONV_CUT: code = Q_CUT; break;
    case MMB_PROOF_CONV_SAVE: code = Q_CONV_SAVE; break;
    case MMB_PROOF_SAVE: code = Q_SAVE; break;
    case MMB_PROOF_SORRY: code = Q_SORRY; break;
    default: return fail(v, MM0_MALFORMED, mode == MODE_DEF ?
                         "unknown opcode in def" : "unknown opcode in theorem");
    }
    return perform(v, mode, cmd.data, v->program->answers[code], NULL);
}

static bool interpret_unification(Mmb *v, UnifyMode mode, MmbCmd cmd) {
    unsigned code;
    switch (cmd.op) {
    case MMB_UNIFY_REF: code = Q_U_REF; break;
    case MMB_UNIFY_TERM: code = Q_U_TERM; break;
    case MMB_UNIFY_TERM_SAVE: code = Q_U_TERM_SAVE; break;
    case MMB_UNIFY_DUMMY: code = Q_U_DUMMY; break;
    case MMB_UNIFY_HYP:
        ENSURE(mode != U_DEF, "Hyp command not allowed in definition statements");
        code = mode == U_THM ? Q_U_PROOF : Q_U_HYP;
        break;
    default: return fail(v, MM0_MALFORMED, mode == U_DEF ?
                         "unknown opcode in def statement" : "unknown opcode in theorem statement");
    }
    return perform(v, mode == U_DEF ? MODE_DEF : MODE_THM, cmd.data, v->program->answers[code], NULL);
}
