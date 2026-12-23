/* Run the clauses of MM0Proofs.module on the MMB reader's occurrences. A
 * scope holds the pointers returned by its read. Never rebuild a term when
 * checking identity, or confuse an obligation with an equality. */

enum {
    Q_END, Q_NEXT,
    Q_TERM, Q_TERM_SAVE, Q_THM, Q_THM_SAVE, Q_DUMMY, Q_HYP, Q_REF, Q_CONV_REF,
    Q_SAVE, Q_SORRY, Q_CONV, Q_REFL, Q_SYMM, Q_CONG, Q_UNFOLD, Q_CUT, Q_CONV_SAVE,
    Q_U_END, Q_U_NEXT,
    Q_U_TERM, Q_U_TERM_SAVE, Q_U_REF, Q_U_DUMMY, Q_U_PROOF, Q_U_HYP, Q_COUNT
};

/* C, T, S and I stand for the number that the command carries. K and P are
 * the first command of a proof and the rest, U and Q those of a pattern. */
#define PROVE_OP(name, ...) {"prove", name, {__VA_ARGS__}, 'A'}
#define UNIFY_OP(name, ...) {"unify", name, {__VA_ARGS__}, 'A'}
static const CettaProofQuestion commands[Q_COUNT] = {
    [Q_END]={"run","End",{NULL},'A'}, [Q_NEXT]={"run","Next",{"K","P"},'A'},
    [Q_TERM]=PROVE_OP("Term","C"), [Q_TERM_SAVE]=PROVE_OP("TermSave","C"),
    [Q_THM]=PROVE_OP("Thm","T"), [Q_THM_SAVE]=PROVE_OP("ThmSave","T"),
    [Q_DUMMY]=PROVE_OP("Dummy","S"), [Q_HYP]=PROVE_OP("Hyp",NULL), [Q_REF]=PROVE_OP("Ref","I"),
    [Q_CONV_REF]=PROVE_OP("ConvRef","I"), [Q_SAVE]=PROVE_OP("Save",NULL),
    [Q_SORRY]=PROVE_OP("Sorry",NULL), [Q_CONV]=PROVE_OP("Conv",NULL),
    [Q_REFL]=PROVE_OP("Refl",NULL), [Q_SYMM]=PROVE_OP("Symm",NULL),
    [Q_CONG]=PROVE_OP("Cong",NULL), [Q_UNFOLD]=PROVE_OP("Unfold",NULL),
    [Q_CUT]=PROVE_OP("ConvCut",NULL), [Q_CONV_SAVE]=PROVE_OP("ConvSave",NULL),
    [Q_U_END]={"match","UEnd",{NULL},'A'}, [Q_U_NEXT]={"match","UNext",{"U","Q"},'A'},
    [Q_U_TERM]=UNIFY_OP("UTerm","C"), [Q_U_TERM_SAVE]=UNIFY_OP("UTermSave","C"),
    [Q_U_REF]=UNIFY_OP("URef","I"), [Q_U_DUMMY]=UNIFY_OP("UDummy","S"),
    [Q_U_PROOF]=UNIFY_OP("UProof",NULL), [Q_U_HYP]=UNIFY_OP("UHyp",NULL)
};
#undef PROVE_OP
#undef UNIFY_OP

enum {
    TERM_ID = PROOF_OPERATIONS, THM_ID, SORT_ID, HEAP_ID, COMMAND, PROOF, PART, PATTERN,
    RUN, PROVE, MATCH, UNIFY, STATEMENT, BODY,
    SKIP, REFUSE, SEQUENCE, IN_THM, IN_APPLICATION, IN_STATEMENT, IN_DEF,
    READ_EXPR, READ_PROOF, READ_GOAL, READ_EQUALITY, READ_TARGET, READ_HYP,
    MAKE_TERM, FRESH, INSTANTIATE, MATCH_BODY,
    RECALL, REMEMBER, EXHAUSTED, DISCHARGED,
    PUSH_EXPR, PUSH_PROOF, KEEP_EXPR, KEEP_PROOF, ASSUME, PROVABLE, FIELDS, SAVE_PART,
    APART, BIND_DUMMY, TARGET, SAME_REF, HAS_HEAD, BOUND_SORT,
    PUSH_GOAL, PUSH_EQUALITY, KEEP_EQUALITY, IDENTICAL, SAME_HEAD, COMPARE_FIELDS, STORED
};

static const CettaProofOperation actions[] = {
    [TERM_ID]={"C","C"}, [THM_ID]={"T","T"}, [SORT_ID]={"S","S"}, [HEAP_ID]={"I","I"},
    [COMMAND]={"K","K"}, [PROOF]={"P","P"}, [PART]={"U","U"}, [PATTERN]={"Q","Q"},
    [RUN]={"run","AP"}, [PROVE]={"prove","AK"}, [MATCH]={"match","AQ"}, [UNIFY]={"unify","AU"},
    [STATEMENT]={"Statement","QT"}, [BODY]={"Body","QE"},
    [SKIP]={"Skip","A"}, [REFUSE]={"Refuse","A"}, [SEQUENCE]={"Then","AAA"},
    [IN_THM]={"InTheorem","AA"}, [IN_APPLICATION]={"InApplication","AA"},
    [IN_STATEMENT]={"InStatement","AA"}, [IN_DEF]={"InDefinition","AA"},
    [READ_EXPR]={"ReadExpr","A(E->A)"}, [READ_PROOF]={"ReadProof","A(E->A)"},
    [READ_GOAL]={"ReadGoal","A(E->E->A)"}, [READ_EQUALITY]={"ReadEquality","A(E->E->A)"},
    [READ_TARGET]={"ReadTarget","A(E->A)"}, [READ_HYP]={"ReadHyp","A(E->A)"},
    [MAKE_TERM]={"MakeTerm","AC(E->A)"}, [FRESH]={"Fresh","AS(E->A)"},
    [INSTANTIATE]={"Instantiate","ATA(E->A)"}, [MATCH_BODY]={"MatchBody","AEEA"},
    [RECALL]={"Recall","AI"}, [REMEMBER]={"Remember","A"},
    [EXHAUSTED]={"Exhausted","A"}, [DISCHARGED]={"Discharged","A"},
    [PUSH_EXPR]={"PushExpr","AE"}, [PUSH_PROOF]={"PushProof","AE"},
    [KEEP_EXPR]={"KeepExpr","AE"}, [KEEP_PROOF]={"KeepProof","AE"},
    [ASSUME]={"Assume","AE"}, [PROVABLE]={"Provable","AE"},
    [FIELDS]={"Fields","AE"}, [SAVE_PART]={"SavePart","AE"},
    [APART]={"Apart","AE"}, [BIND_DUMMY]={"BindDummy","AE"}, [TARGET]={"Target","AE"},
    [SAME_REF]={"SameReference","AIE"}, [HAS_HEAD]={"HasHead","ACE"}, [BOUND_SORT]={"BoundSort","ASE"},
    [PUSH_GOAL]={"PushGoal","AEE"}, [PUSH_EQUALITY]={"PushEquality","AEE"},
    [KEEP_EQUALITY]={"KeepEquality","AEE"}, [IDENTICAL]={"Identical","AEE"},
    [SAME_HEAD]={"SameHead","AEE"}, [COMPARE_FIELDS]={"CompareFields","AEE"},
    [STORED]={"Stored","AIEE"}
};

/* The reader performs one command and then the rest of the stream, so the
 * clauses for a longer stream must say just that. The sorts of K, P, U and
 * Q leave no other command or stream to ask about. */
static bool streams(const CettaProofProgram *p, size_t question) {
    if (question != Q_NEXT && question != Q_U_NEXT) return true;
    uint32_t both = p->answers[question];
    return proof_op(p, both) == SEQUENCE &&
           proof_op(p, proof_arg(p, both, 0)) == (question == Q_NEXT ? PROVE : UNIFY) &&
           proof_op(p, proof_arg(p, both, 1)) == (question == Q_NEXT ? RUN : MATCH);
}

const CettaProofLanguage mm0_instructions = {
    commands, Q_COUNT, actions, sizeof actions / sizeof *actions, streams
};

/* The machine is proving a theorem, or it is matching a pattern: to apply a
 * theorem, to check a statement against its proof, or for a definition. Each
 * activity is named by the guard that holds in it. The body of a definition
 * admits no guarded action. */
static bool perform(Mmb *v, unsigned activity, uint32_t number, uint32_t action,
                    const CettaProofBinding *env) {
    const CettaProofProgram *p = v->program;
    unsigned op = proof_op(p, action);
    uint32_t first = proof_arg(p, action, 0), second = proof_arg(p, action, 1);
    MbExpr *x = NULL, *y = NULL;
    uint32_t scope = first;
    switch (op) {
    case SKIP: return true;
    case REFUSE: return fail(v, MM0_REFUSED, "proof uses Sorry");
    case SEQUENCE:
        return perform(v, activity, number, first, env) && perform(v, activity, number, second, env);
    case IN_THM: case IN_APPLICATION: case IN_STATEMENT: case IN_DEF:
        ENSURE(activity == op, op == IN_THM ? "invalid opcode in def" :
               op == IN_DEF ? "Dummy command not allowed in theorem statements" :
                              "Hyp command not allowed in definition statements");
        return perform(v, activity, number, first, env);
    case RECALL:
        ENSURE(number < v->hp && SLOT_TAG(v->heap[number]) != SLOT_CONV, "bad ref step");
        return push(v, v->heap[number]);
    case REMEMBER: return remember(v);
    case EXHAUSTED:
        ENSURE(!v->usp, "unfinished unify stack");
        return true;
    case DISCHARGED:
        ENSURE(activity != IN_STATEMENT || !v->hsp, "unfinished hypothesis stack");
        return true;
    case MATCH: {
        /* The pattern belongs to the instance whose arguments are the parts. */
        const uint8_t *pattern;
        if (proof_op(p, first) == STATEMENT) {
            ENSURE(activity == IN_APPLICATION, "statement without an instance");
            pattern = statement_of(v, number);
        } else {
            x = proof_bound(p, env, proof_arg(p, first, 0));
            ENSURE(activity == IN_DEF && x, "body without an instance");
            CHECK(body_of(v, x, &pattern));
        }
        int64_t saved = v->command;
        bool matched = run_pattern(v, activity == IN_DEF ? U_DEF : U_THM, pattern);
        v->command = saved;
        return matched;
    }
    case READ_EXPR: CHECK(pop_as(v, SLOT_EXPR, &x)); break;
    case READ_PROOF: CHECK(pop_as(v, SLOT_PROOF, &x)); break;
    case READ_GOAL: CHECK(pop_as(v, SLOT_CO_CONV, &x) && pop_as(v, SLOT_EXPR, &y)); break;
    case READ_EQUALITY: CHECK(pop_as(v, SLOT_CONV, &x) && pop_as(v, SLOT_EXPR, &y)); break;
    case READ_TARGET:
        ENSURE(v->usp, "unify stack underflow");
        x = v->ustack[--v->usp];
        break;
    case READ_HYP:
        ENSURE(v->hsp, "hypothesis stack underflow");
        x = v->hyps[--v->hsp];
        break;
    case MAKE_TERM:
        CHECK(proof_term(v, activity == IN_THM ? MODE_THM : MODE_DEF, number, &x));
        scope = second;
        break;
    case FRESH:
        CHECK(fresh_binder(v, number, &x));
        scope = second;
        break;
    case INSTANTIATE:
        CHECK(theorem_instance(v, number, &x) && perform(v, IN_APPLICATION, number, second, env));
        scope = proof_arg(p, action, 2);
        break;
    }
    if (x) {
        CettaProofBinding outer = {x, env}, inner = {y, &outer};
        uint32_t body = proof_arg(p, scope, 0);
        return y ? perform(v, activity, number, proof_arg(p, body, 0), &inner) :
                   perform(v, activity, number, body, &outer);
    }

    /* A number is read from the command, so an operation that has one
     * takes its expressions after it. */
    bool numbered = op == STORED || (op >= SAME_REF && op <= BOUND_SORT);
    x = proof_bound(p, env, proof_arg(p, action, numbered));
    if (!x) return fail(v, MM0_UNSUPPORTED, "unbound operand");
    switch (op) {
    case PUSH_EXPR: return push(v, slot(x, SLOT_EXPR));
    case PUSH_PROOF: return push(v, slot(x, SLOT_PROOF));
    case KEEP_EXPR: return push_heap(v, slot(x, SLOT_EXPR));
    case KEEP_PROOF: return push_heap(v, slot(x, SLOT_PROOF));
    case PROVABLE:
        ENSURE(v->sorts[MMB_TYPE_SORT(x->type)] & MM0_SORT_PROVABLE, "hypothesis should have provable sort");
        return true;
    case ASSUME: return push_hypothesis(v, x);
    case SAME_REF:
        ENSURE(number < v->uhp, "bad ref step");
        ENSURE((MbExpr *)(v->uheap[number] & ~UHEAP_SAVED) == x, "unify failure at ref");
        return true;
    case HAS_HEAD:
        ENSURE(x->app && x->id == number, "unify failure at term");
        return true;
    case FIELDS:
        for (size_t j = x->nargs; j-- > 0;) CHECK(push_ustack(v, x->args[j]));
        return true;
    case SAVE_PART: return push_uheap(v, (uintptr_t)x | UHEAP_SAVED);
    case BOUND_SORT:
        ENSURE(!x->app && (x->type >> 56) == (0x80u | number), "unify failure at dummy");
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
    y = proof_bound(p, env, proof_arg(p, action, 1 + numbered));
    if (!y) return fail(v, MM0_UNSUPPORTED, "unbound operand");
    switch (op) {
    case PUSH_GOAL: return push(v, slot(y, SLOT_EXPR)) && push(v, slot(x, SLOT_CO_CONV));
    case PUSH_EQUALITY: return push(v, slot(y, SLOT_EXPR)) && push(v, slot(x, SLOT_CONV));
    case KEEP_EQUALITY: return save_equality(v, x, y);
    case STORED: {
        ENSURE(number < v->hp && SLOT_TAG(v->heap[number]) == SLOT_CONV, "bad ref step");
        const MbConv *e = SLOT_PTR(v->heap[number]);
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
    case MATCH_BODY:
        return definition_instance(v, x, y) &&
               perform(v, IN_DEF, number, proof_arg(p, action, 2), env);
    default: return fail(v, MM0_UNSUPPORTED, "unknown instruction");
    }
}

static bool interpret_proof(Mmb *v, ProofMode mode, MmbCmd cmd) {
    unsigned code;
    switch (cmd.op) {
    case MMB_CMD_END: code = Q_END; break;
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
    case MMB_PROOF_SORRY:
        /* A page says what a complete proof is.  Whether a theory keeps an
         * incomplete one is not its question. */
        if (v->may_omit) return omit(v);
        code = Q_SORRY;
        break;
    default: return fail(v, MM0_MALFORMED, mode == MODE_DEF ?
                         "unknown opcode in def" : "unknown opcode in theorem");
    }
    return perform(v, mode == MODE_THM ? IN_THM : 0, cmd.data, v->program->answers[code], NULL);
}

/* The purpose of the match tells whether a hypothesis is one that a proof
 * on the stack must supply or one that the proof has assumed. */
static bool interpret_unification(Mmb *v, UnifyMode mode, MmbCmd cmd) {
    static const unsigned activity[] = {
        [U_DEF]=IN_DEF, [U_THM]=IN_APPLICATION, [U_THM_END]=IN_STATEMENT
    };
    unsigned code;
    switch (cmd.op) {
    case MMB_CMD_END: code = Q_U_END; break;
    case MMB_UNIFY_REF: code = Q_U_REF; break;
    case MMB_UNIFY_TERM: code = Q_U_TERM; break;
    case MMB_UNIFY_TERM_SAVE: code = Q_U_TERM_SAVE; break;
    case MMB_UNIFY_DUMMY: code = Q_U_DUMMY; break;
    case MMB_UNIFY_HYP: code = mode == U_THM ? Q_U_PROOF : Q_U_HYP; break;
    default: return fail(v, MM0_MALFORMED, mode == U_DEF ?
                         "unknown opcode in def statement" : "unknown opcode in theorem statement");
    }
    return perform(v, activity[mode], cmd.data, v->program->answers[code], NULL);
}
