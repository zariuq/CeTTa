#include "mg_program.h"

/* The clauses of MegalodonProofs.module are run once on each former. An
 * operand is a name for the part at its position. A body is a function of
 * the variable that its former binds. */
static const CettaProofQuestion inputs[MI_COUNT] = {
    [MI_TM+MG_TM_DB-1]   = {"infer","Local",{"V"},'T'},
    [MI_TM+MG_TM_NAME-1] = {"infer","Named",{"N"},'T'},
    [MI_TM+MG_TM_PRIM-1] = {"infer","Primitive",{"I"},'T'},
    [MI_TM+MG_TM_AP-1]   = {"infer","App",{"F","X"},'T'},
    [MI_TM+MG_TM_LAM-1]  = {"infer","Lam",{"A","^B"},'T'},
    [MI_TM+MG_TM_IMP-1]  = {"infer","Imp",{"F","X"},'T'},
    [MI_TM+MG_TM_ALL-1]  = {"infer","All",{"A","^B"},'T'},
    [MI_TM+MG_TM_TAP-1]  = {"infer","TypeApp",{"F","A"},'T'},
    [MI_TM+MG_TM_TLAM-1] = {"infer","TypeLam",{"^C"},'T'},
    [MI_TM+MG_TM_TALL-1] = {"infer","TypeAll",{"^C"},'T'},
    [MI_PF+MG_PF_GPA-1]  = {"prove","Hole",{"N"},'J'},
    [MI_PF+MG_PF_HYP-1]  = {"prove","Hyp",{"H"},'J'},
    [MI_PF+MG_PF_KNOWN-1]= {"prove","Known",{"N"},'J'},
    [MI_PF+MG_PF_TMAP-1] = {"prove","TermApp",{"P","X"},'J'},
    [MI_PF+MG_PF_PFAP-1] = {"prove","ProofApp",{"P","Q"},'J'},
    [MI_PF+MG_PF_PLAM-1] = {"prove","ProofLam",{"X","^R"},'J'},
    [MI_PF+MG_PF_TLAM-1] = {"prove","TermLam",{"A","^S"},'J'},
    [MI_PF+MG_PF_TPAP-1] = {"prove","ProofTypeApp",{"P","A"},'J'},
    [MI_PF+MG_PF_TPLAM-1]= {"prove","ProofTypeLam",{"^U"},'J'}
};

/* Sorts: T a type, E a term, P a proof, J a theorem, N a name, I an index.
 * The variables for terms V, for types W and for hypotheses H differ, so a
 * program cannot use one where the machine has another. */
static const CettaProofOperation operations[] = {
    [MI_F]={"F","E"}, [MI_X]={"X","E"}, [MI_A]={"A","T"},
    [MI_B]={"B","EV"}, [MI_C]={"C","EW"}, [MI_P]={"P","P"}, [MI_Q]={"Q","P"},
    [MI_R]={"R","PH"}, [MI_S]={"S","PV"}, [MI_U]={"U","PW"},
    [MI_V]={"V","V"}, [MI_H]={"H","H"}, [MI_N]={"N","N"}, [MI_I]={"I","I"},

    [MI_INFER]={"infer","TE"},
    [MI_LOOKUP]={"Lookup","TV"}, [MI_DECLARED]={"Declared","TN"},
    [MI_BUILTIN]={"BuiltinType","TI"}, [MI_PROP]={"Prop","T"}, [MI_PREFIX]={"PrefixOnly","T"},
    [MI_PLAIN]={"Plain","TT"}, [MI_DOMAIN]={"Domain","TT"}, [MI_RANGE]={"Range","TT"},
    [MI_SPECIALIZE]={"Specialize","TTT"}, [MI_ARROW]={"Arrow","TTT"},
    [MI_POLYMORPHIC]={"Polymorphic","T(W->T)"}, [MI_UNDER_TERM]={"UnderTerm","TT(V->T)"},
    [MI_EXPECT]={"Expect","TTTT"}, [MI_CHECK_CLOSED]={"CheckClosed","TET"},

    [MI_PROVE]={"prove","JP"},
    [MI_HYP]={"Assumption","JH"}, [MI_CITE]={"Citation","JN"}, [MI_MISSING]={"MissingProof","JN"},
    [MI_HEAD]={"Head","JJ"}, [MI_DOMAIN_OF]={"DomainOf","TJ"},
    [MI_ANTECEDENT]={"Antecedent","EJ"}, [MI_CONSEQUENT]={"Consequent","JJ"},
    [MI_OPEN_TERM]={"OpenTerm","JJE"}, [MI_OPEN_TYPE]={"OpenType","JTJ"},
    [MI_DISCHARGE]={"Discharge","JE(H->J)"}, [MI_GENERALIZE]={"Generalize","JT(V->J)"},
    [MI_GENERALIZE_TYPE]={"GeneralizeType","J(W->J)"},
    [MI_CHECK_TYPE]={"CheckType","JTTJ"}, [MI_CHECK_CONVERSION]={"CheckConversion","JJEJ"},
    [MI_CLOSED]={"ClosedContext","JJ"}
};

/* The machine asks for a part in the context where its operation stands. A
 * body stands there below the one entry that its former binds, and every
 * other operand without a new entry. */
static bool placed(const CettaProofProgram *p, uint32_t expr, unsigned entries) {
    unsigned op = proof_op(p, expr);
    switch (op) {
    case PROOF_VARIABLE: return false;
    case PROOF_SCOPE: ++entries; break;
    case MI_B: case MI_C: case MI_R: case MI_S: case MI_U:
        return entries == 1 && proof_op(p, proof_arg(p, expr, 0)) == PROOF_VARIABLE;
    default:
        if (op < MI_INFER) return !entries;
    }
    for (uint32_t i = 0; i < p->nodes[expr].arity; ++i)
        if (!placed(p, proof_arg(p, expr, i), entries)) return false;
    return true;
}

static bool admits(const CettaProofProgram *p, size_t question) {
    return placed(p, p->answers[question], 0);
}

const CettaProofLanguage mg_inference = {
    inputs, MI_COUNT, operations, sizeof operations / sizeof *operations, admits
};
