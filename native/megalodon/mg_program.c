#include "mg_program.h"

/* The machine supplies the ordinary pieces of the input. Each abstract
 * operand stays in its own scope, including a proof body over a type. */
static const CettaProofQuestion inputs[MI_COUNT] = {
    [MI_TM+MG_TM_DB-1]   = {"infer","Local",{NULL},'T'},
    [MI_TM+MG_TM_NAME-1] = {"infer","Named",{NULL},'T'},
    [MI_TM+MG_TM_PRIM-1] = {"infer","Primitive",{NULL},'T'},
    [MI_TM+MG_TM_AP-1]   = {"infer","App",{"F","X"},'T'},
    [MI_TM+MG_TM_LAM-1]  = {"infer","Lam",{"A","^B"},'T'},
    [MI_TM+MG_TM_IMP-1]  = {"infer","Imp",{"F","X"},'T'},
    [MI_TM+MG_TM_ALL-1]  = {"infer","All",{"A","^B"},'T'},
    [MI_TM+MG_TM_TAP-1]  = {"infer","TypeApp",{"F","A"},'T'},
    [MI_TM+MG_TM_TLAM-1] = {"infer","TypeLam",{"^B"},'T'},
    [MI_TM+MG_TM_TALL-1] = {"infer","TypeAll",{"^B"},'T'},
    [MI_PF+MG_PF_GPA-1]  = {"prove","Hole",{NULL},'E'},
    [MI_PF+MG_PF_HYP-1]  = {"prove","Hyp",{NULL},'E'},
    [MI_PF+MG_PF_KNOWN-1]= {"prove","Known",{NULL},'E'},
    [MI_PF+MG_PF_TMAP-1] = {"prove","TermApp",{"P","X"},'E'},
    [MI_PF+MG_PF_PFAP-1] = {"prove","ProofApp",{"P","Q"},'E'},
    [MI_PF+MG_PF_PLAM-1] = {"prove","ProofLam",{"X","^R"},'E'},
    [MI_PF+MG_PF_TLAM-1] = {"prove","TermLam",{"A","^R"},'E'},
    [MI_PF+MG_PF_TPAP-1] = {"prove","ProofTypeApp",{"P","A"},'E'},
    [MI_PF+MG_PF_TPLAM-1]= {"prove","ProofTypeLam",{"^R"},'E'}
};

static const CettaProofOperation operations[] = {
    [MI_F]={"F","E"}, [MI_X]={"X","E"}, [MI_A]={"A","T"},
    [MI_B]={"B","EV"}, [MI_P]={"P","P"}, [MI_Q]={"Q","P"}, [MI_R]={"R","PV"},
    [MI_LOOKUP]={"Lookup","T"}, [MI_DECLARED]={"Declared","T"},
    [MI_BUILTIN]={"BuiltinType","T"}, [MI_PROP]={"Prop","T"}, [MI_PREFIX]={"PrefixOnly","T"},
    [MI_TYPE_OF]={"TypeOf","TE"}, [MI_ARROW_HEAD]={"AsArrow","TT"},
    [MI_DOMAIN]={"Domain","TT"}, [MI_RANGE]={"Range","TT"}, [MI_ALL_BODY]={"AllBody","TT"},
    [MI_PLAIN]={"Plain","TT"}, [MI_EXPECT]={"Expect","TTTT"}, [MI_ARROW]={"Arrow","TTT"},
    [MI_UNDER_TERM]={"UnderTerm","TT(V->T)"}, [MI_UNDER_TYPE]={"UnderType","T(V->T)"},
    [MI_POLYMORPHIC]={"Polymorphic","TT"}, [MI_SPECIALIZE]={"Specialize","TTT"},
    [MI_HYP]={"Assumption","E"}, [MI_CITE]={"Citation","E"}, [MI_MISSING]={"MissingProof","E"},
    [MI_JUDGMENT]={"Judgment","EP"}, [MI_HEAD]={"Head","EE"}, [MI_FORALL]={"AsForall","EE"},
    [MI_IMPLICATION]={"AsImplication","EE"}, [MI_UNIVERSAL]={"AsUniversal","EE"},
    [MI_DOMAIN_OF]={"DomainOf","TE"}, [MI_BODY_OF]={"BodyOf","EE"},
    [MI_ANTECEDENT]={"Antecedent","EE"}, [MI_CONSEQUENT]={"Consequent","EE"},
    [MI_OPEN_TERM]={"OpenTerm","EEE"}, [MI_OPEN_TYPE]={"OpenType","ETE"},
    [MI_CHECK_TYPE]={"CheckType","ETTE"}, [MI_CHECK_CONVERSION]={"CheckConversion","EEEE"},
    [MI_DISCHARGE]={"Discharge","EE(V->E)"}, [MI_GENERALIZE]={"Generalize","ET(V->E)"},
    [MI_GENERALIZE_TYPE]={"GeneralizeType","E(V->E)"}, [MI_CLOSED]={"ClosedContext","EE"}
};

const CettaProofLanguage mg_inference = {
    inputs, MI_COUNT, operations, sizeof operations / sizeof *operations
};
