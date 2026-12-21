/* Interpret a composition from either authoring language. E is a scoped
 * expression, P a typing derivation, Q a conversion. Slots are projections
 * of the input. All proof constructors pass through lean_issue. */
#include "lean_operations.h"

static const CettaProofQuestion questions[LP_COUNT] = {
    [LP_VAR] = {"derive", "Local", {"I"}, 'P'},
    [LP_SORT] = {"derive", "lean:sort", {"U"}, 'P'},
    [LP_CONST] = {"derive", "lean:const", {"Label","Levels"}, 'P'},
    [LP_NAT] = {"derive", "Natural", {NULL}, 'P'},
    [LP_STRING] = {"derive", "TextValue", {NULL}, 'P'},
    [LP_APP] = {"derive", "lean:app", {"F","X"}, 'P'},
    [LP_LAM] = {"derive", "lean:lam", {"A","^B"}, 'P'},
    [LP_PI] = {"derive", "lean:pi", {"A","^B"}, 'P'},
    [LP_LET] = {"derive", "lean:let", {"X","A","^B"}, 'P'},
    [LP_PROJ] = {"derive", "Field", {"X"}, 'P'},
    [LP_CHECK] = {"derive", "HasType", {"X","A"}, 'P'},
    [LP_APP_EQ] = {"derive", "Applications", {"F","X","G","Y"}, 'Q'},
    [LP_LAM_EQ] = {"derive", "Functions", {"A","^B","C","^D"}, 'Q'},
    [LP_PI_EQ] = {"derive", "Products", {"A","^B","C","^D"}, 'Q'},
    [LP_BETA] = {"derive", "Beta", {"^B","X"}, 'Q'},
    [LP_ZETA] = {"derive", "Zeta", {"^B","X"}, 'Q'},
    [LP_EXPOSE] = {"derive", "ExposeType", {"H"}, 'P'},
    [LP_SORT_EQ] = {"derive", "SameSort", {"X","Y"}, 'Q'},
    [LP_CONST_EQ] = {"derive", "SameConstant", {"X","Y"}, 'Q'},
    [LP_FIELD_EQ] = {"derive", "SameField", {"X","Y"}, 'Q'},
    [LP_IRREL] = {"derive", "Proofs", {"X","Y"}, 'Q'},
    [LP_ETA] = {"derive", "Extensional", {"X"}, 'Q'},
    [LP_STRUCT] = {"derive", "Structure", {"X"}, 'Q'},
    [LP_LOOKUP] = {"evaluateHead", "DefinedLocal", {"X"}, 'Q'},
    [LP_APPLIED_LAMBDA] = {"evaluateHead", "AppliedLambda", {"X"}, 'Q'},
    [LP_DELTA] = {"evaluateHead", "Definition", {"X"}, 'Q'},
    [LP_IOTA] = {"evaluateHead", "Eliminate", {"X","P"}, 'Q'},
    [LP_SINGLETON] = {"evaluateHead", "Singleton", {"X"}, 'Q'},
    [LP_QUOT] = {"evaluateHead", "Quotient", {"X","P"}, 'Q'},
    [LP_FIELD] = {"evaluateHead", "Selection", {"X","P"}, 'Q'},
    [LP_REBUILD] = {"evaluateHead", "UnderProjection", {"X","P"}, 'Q'},
    [LP_UNPACK] = {"evaluateHead", "Unpack", {"X"}, 'Q'},
    [LP_UNARY] = {"evaluateHead", "Unary", {"X"}, 'Q'},
    [LP_BINARY] = {"evaluateHead", "Binary", {"X"}, 'Q'},
    [LP_OFFSET] = {"evaluateHead", "AddOffset", {"X","P"}, 'Q'},
    [LP_WHNF] = {"derive", "WeakHead", {"X"}, 'Q'},
    [LP_FIELD_HEAD] = {"evaluateHead", "ProjectionHead", {"X"}, 'Q'},
    [LP_REC_HEAD] = {"evaluateHead", "RecursorHead", {"X"}, 'Q'},
    [LP_APP_HEAD] = {"evaluateHead", "ApplicationHead", {"X"}, 'Q'},
    [LP_DEF_EQ] = {"conversion", "Equality", {"X","Y"}, 'S'},
    [LP_ZERO] = {"level:form", "lean:zero", {NULL}, 'M'},
    [LP_PARAM] = {"level:form", "lean:param", {"I"}, 'M'},
    [LP_SUCC] = {"level:form", "lean:succ", {"U"}, 'M'},
    [LP_MAX] = {"level:form", "lean:max", {"U","V"}, 'M'},
    [LP_IMAX] = {"level:form", "lean:imax", {"U","V"}, 'M'},
    [LP_BELOW] = {"level:order", "Below", {"U","V"}, 'T'},
    [LP_PRODUCT_LEVEL] = {"level:product", "Family", {"U","V"}, 'U'},
    [LP_AS_PI] = {"derive", "FunctionType", {"H"}, 'P'},
    [LP_AS_SORT] = {"derive", "SortType", {"H"}, 'P'},
    [LP_AS_PROP] = {"derive", "Proposition", {"H"}, 'P'},
    [LP_TRANSPORT] = {"derive", "Transport", {"H","Q"}, 'P'}
};

static const CettaProofOperation operations[] = {
    [F]={"F","E"}, [G]={"G","E"}, [X]={"X","E"}, [Y]={"Y","E"},
    [A]={"A","E"}, [B]={"B","EE"}, [C]={"C","E"}, [D]={"D","EE"},
    [INFER]={"Infer","PE"}, [CHECK]={"Check","PEE"}, [COMPARE]={"Compare","QEE"},
    [TYPE_OF]={"TypeOf","EP"}, [DOMAIN]={"Domain","EE"}, [INSTANTIATE]={"Instantiate","EEE"},
    [AS_PI]={"AsPi","PP"}, [AS_SORT]={"AsSort","PP"}, [EXPOSE]={"Expose","PP"},
    [VARIABLE]={"Variable","PE"}, [UNIVERSE]={"Universe","PE"},
    [CONSTANT]={"Constant","PE"}, [LITERAL_TYPE]={"LiteralType","PE"},
    [LOCAL_TYPE]={"LocalType","EI"}, [MAKE_SORT]={"lean:sort","EU"},
    [LABEL]={"Label","J"}, [LEVELS]={"Levels","V"},
    [NAME_OF]={"NameOf","JE"}, [LEVELS_OF]={"LevelsOf","VE"},
    [TYPE_SCHEME]={"TypeScheme","KJ"}, [AT_LEVELS]={"AtLevels","EKV"},
    [HAS_NATURALS]={"HasNaturals","T"}, [HAS_STRINGS]={"HasStrings","T"},
    [NAT_TYPE]={"NatType","E"}, [STRING_TYPE]={"StringType","E"},
    [APPLY]={"Apply","PEPP"}, [ABSTRACT]={"Abstract","PP(E->P)"}, [PRODUCT]={"Product","PP(E->P)"},
    [DEFINE]={"Define","PPP(E->P)"}, [PROJECT]={"Project","PPPE"}, [CONVERT]={"Convert","PPQ"},
    [APP_EQ]={"AppEq","QQQ"}, [LAM_EQ]={"LamEq","QQ(E->Q)"}, [PI_EQ]={"PiEq","QQ(E->Q)"},
    [BETA_STEP]={"BetaStep","QE"}, [ZETA_STEP]={"ZetaStep","QE"},
    [H]={"H","P"}, [P]={"P","Q"}, [Q]={"Q","Q"}, [GIVEN]={"Given","QTQ"}, [WHNF]={"Whnf","QE"},
    [DATA_HEAD]={"DataHead","QE"}, [OPERAND]={"Operand","QE"},
    [SAME_NAME]={"SameName","TEE"}, [EQUAL_LEVELS]={"EqualLevels","TEE"},
    [SAME_PROJECTION]={"SameProjection","TEE"}, [SORT_EQ]={"SortEq","QEE"},
    [CONST_EQ]={"ConstEq","QEE"}, [RECEIVER]={"Receiver","EE"}, [FIELD_EQ]={"FieldEq","QEEQ"},
    [AS_PROP]={"AsProp","PP"}, [IRREL]={"ProofIrrel","QPPPQ"}, [ETA_STEP]={"EtaStep","QPE"},
    [MAKE_LAM]={"lean:lam","EE(E->E)"}, [MAKE_APP]={"lean:app","EEE"},
    [CONSTRUCTOR]={"Constructor","EE"}, [PARAMETERS]={"Parameters","LE"},
    [PROJECTIONS]={"Projections","LEE"}, [RECORD_ETA]={"RecordEta","QPE"},
    [RIGHT]={"Right","EQ"}, [OPERATOR]={"Operator","EE"}, [FUNCTION]={"Function","EE"},
    [ARGUMENT]={"Argument","EE"}, [FOURTH]={"FourthArgument","EE"},
    [ARGUMENTS]={"Arguments","LE"}, [FIELDS]={"Fields","LE"}, [PREFIX]={"BeforeIndices","LE"},
    [APPEND]={"Append","LLL"}, [ONE]={"One","LE"}, [TWO]={"Two","LEE"},
    [FOLD]={"Fold","EEL(E->E->E)"}, [OPEN_ALL]={"OpenAll","EEL"},
    [LOCAL_VALUE]={"LocalValue","EE"}, [LOCAL_STEP]={"LocalStep","QE"},
    [BODY_SCHEME]={"BodyScheme","KJ"}, [DELTA_STEP]={"DeltaStep","QE"},
    [AS_CTOR]={"ConstructorForm","EE"}, [METHOD_SCHEME]={"MethodScheme","KJJ"},
    [IOTA_STEP]={"IotaStep","QEQ"}, [ONLY_CASE]={"OnlyCase","EE"}, [AS_QUOT_MK]={"AsQuotMk","EE"},
    [QUOT_STEP]={"QuotStep","QEQ"}, [FIELD_AT]={"FieldAt","EEL"}, [FIELD_STEP]={"FieldStep","QEQ"},
    [NEW_RECEIVER]={"ReplaceReceiver","EEE"}, [EXPAND_LITERAL]={"ExpandLiteral","EE"},
    [LITERAL_STEP]={"LiteralStep","QE"}, [PRIMITIVE]={"Primitive","EEL"},
    [COMPUTE_ONE]={"ComputeOne","QEQ"}, [COMPUTE_TWO]={"ComputeTwo","QEQQ"},
    [NAT_CASE]={"NatCase","EEE(E->E)"}, [NAT_SUCC]={"NatSucc","E"}, [OFFSET_STEP]={"OffsetStep","QEQ"},
    [ITERATE]={"Iterate","QE(E->Q)"}, [FIRST]={"First","QQQ"}, [HEAD_STEP]={"HeadStep","QE"},
    [SELECT]={"Select","QEQ"}, [RETARGET]={"Retarget","QEQ"}, [CHANGED]={"Changed","TQ"},
    [BY_CASE]={"ByCase","QEQ"}, [HAS_K]={"HasK","TE"}, [UNIQUE_PROOF]={"UniqueProof","QE"},
    [RECORD_ELIM]={"RecordElim","TE"}, [EXPAND_RECORD]={"ExpandRecord","QE"},
    [PROOF_FORM]={"ProofForm","QE"},
    [AT_BETA]={"AtBeta","QE"}, [AT_REC]={"AtRecursor","TE"}, [AT_QUOT]={"AtQuotient","TE"},
    [USE_REC]={"UseRecursor","QE"}, [USE_QUOT]={"UseQuotient","QEQ"},
    [MAY_UNFOLD]={"MayUnfold","TE"}, [ARITHMETIC]={"Arithmetic","QE"}, [UNFOLD]={"Unfold","QE"},
    [POSITIVE_NUMERAL]={"PositiveNumeral","TE"}, [ZERO_NUMERAL]={"ZeroNumeral","TE"},
    [ZERO_UNIT]={"RightUnitZero","TE"}, [EITHER]={"Either","TTT"}, [ADDITION]={"Addition","TE"},
    [BY_OFFSET]={"ByOffset","QEQ"},
    [UNDER_APP]={"UnderApplication","QE"}, [CONSTRUCTOR_WITNESS]={"ConstructorWitness","QE"},
    [EARLIER]={"Earlier","SSS"}, [SOLVE]={"Solve","SQ"}, [STUCK]={"Stuck","ST"},
    [ADVANCE]={"Advance","SQQ"}, [ATTEMPT]={"Attempt","QQ"}, [REVERSE]={"Reverse","QQ"}, [IDENTICAL]={"Identical","QEE"},
    [COMMON_DEF]={"CommonDefinition","QEE"}, [OBSERVE]={"Observe","QEE"},
    [REDUCE_OFFSET]={"ReduceOffset","QEE"}, [SAME_RECEIVER]={"SameReceiver","QEE"},
    [VISIBLE_FIELD]={"VisibleField","QEE"},
    [SIMILAR]={"Similar","TEE"}, [DISSIMILAR]={"Dissimilar","TEE"},
    [CONGRUENT]={"Congruent","QEE"}, [PROOF_CANDIDATE]={"ProofCandidate","TEE"},
    [PROOF_EQUALITY]={"ProofEquality","QEE"}, [IS_PROOF]={"IsProof","TE"},
    [INCOMPATIBLE]={"Incompatible","TEE"},
    [EXPAND_STRING]={"ExpandString","QEE"}, [PRINCIPAL]={"Principal","QE"},
    [PREFERRED]={"Preferred","QEE"}, [EXPAND_ETA]={"ExpandEta","QEE"},
    [UNIT_EQUALITY]={"UnitEquality","QEE"}, [EXPAND_NUMBER]={"ExpandNumber","QEE"},
    [LEVEL_U]={"U","U"}, [LEVEL_V]={"V","U"}, [LEVEL_INDEX]={"I","I"},
    [NORMAL]={"Normal","MU"}, [EMPTY_MAX]={"EmptyMax","M"}, [ONE_TERM]={"OneTerm","MR"},
    [JOIN_MAX]={"JoinMax","MMM"}, [COLLECT]={"Collect","MM(R->M)"}, [PARAMETER]={"Parameter","RI"},
    [CONSTANT_ONE]={"ConstantOne","R"}, [RAISE]={"Raise","RR"}, [GUARD]={"Guard","GR"},
    [RESTRICT]={"Restrict","RRG"}, [EVERY]={"Every","TM(R->T)"}, [SOME_OF]={"SomeOf","TM(R->T)"},
    [BOTH]={"Both","TTT"}, [SUBSET]={"Subset","TGG"}, [IF_CONSTANT]={"IfConstant","TRTT"},
    [SAME_BASE]={"SameBase","TRR"}, [AT_MOST]={"AtMost","TNN"},
    [OFFSET_OF]={"Offset","NR"}, [MINIMUM]={"Minimum","NR"},
    [CTOR_TYPE]={"ConstructorType","EEE"}, [EARLIER_FIELDS]={"EarlierFields","LE"},
    [DOMAIN_AFTER]={"DomainAfter","EEL"}, [LAST_MENTIONED]={"LastMentioned","LE"},
    [IF_DATA]={"IfData","PPPP"}, [PROJECT_PROOF]={"ProjectProof","PPPPL(E->P)"},
    [CHOOSE_TYPE]={"ChooseType","PTPP"}, [REQUIRE_TYPE]={"Require","PTP"},
    [IS_PI]={"IsPi","TE"}, [IS_SORT]={"IsSort","TE"}, [PROP_TYPE]={"PropType","E"},
    [SAME_EXPR]={"SameExpr","TEE"}, [PRESERVES]={"PreservesFormation","TQ"},
    [COERCE]={"Coerce","PPQ"}, [COERCE_AT]={"CoerceAt","PPQP"},
    [CHOOSE_LEVEL]={"ChooseLevel","UTUU"}, [SAME_LEVEL]={"SameLevel","TUU"},
    [NO_HIGHER]={"NoHigher","TUU"}, [LEVEL_ZERO]={"lean:zero","U"},
    [LEVEL_SUCC]={"lean:succ","UU"}, [LEVEL_MAX]={"lean:max","UUU"},
    [LEVEL_IMAX]={"lean:imax","UUU"}
};

const CettaProofLanguage lean_inference = {
    questions, LP_COUNT, operations, sizeof operations / sizeof *operations
};

typedef struct { LeanTerm context, term; } Demand;
typedef struct { LeanTerm term; uint32_t depth; } BoundTerm;

typedef struct {
    LeanKernel *k;
    LeanQuestion question;
    LeanTerm a, b;
    LeanProof left, right;
    const CettaProofBinding *bindings;
    uint32_t depth;
    bool unfold;
    TcTerm exposed;
    LeanProof proof;
    Demand *need;
    LeanTerm *force;
} Instance;

/* Accessors on a checked environment. The procedure chooses the
 * arguments, the method and how to instantiate its binders. */
static const LeanDecl *declaration(LeanKernel *k, LeanTerm x) {
    return tag(k, x) == L_CONST ? lean_find(k, first(k, x)) : NULL;
}

static LeanTerm arguments(LeanKernel *k, LeanTerm e, unsigned which) {
    uint32_t count;
    LeanTerm head = lean_spine(k, e, &count);
    uint32_t skip = 0, n = count;
    const LeanDecl *d = declaration(k, head);
    if (which == PARAMETERS) {
        if (!d || d->num_params > n) return 0;
        n = d->num_params;
        skip = count - n;
    } else if (which == PREFIX) {
        if (!d || d->kind != LD_REC || n <= d->indices) return 0;
        skip = d->indices + 1;
        n -= skip;
    } else if (which == FIELDS) {
        if (tag(k, e) == L_STRING || tag(k, e) == L_BYTES) {
            LeanTerm data = lean_literal_payload(k, e);
            return data ? LEAN_TUPLE(k, data) : 0;
        }
        if (!d || d->kind != LD_CTOR || count != d->num_params+d->fields) return 0;
        n = d->fields;
    }
    if (!n) return k->nil;
    LeanTerm stack[16];
    LeanTerm *xs = n <= 16 ? stack : malloc(n*sizeof(*xs));
    if (!xs) { lean_fail(k, LEAN_RESOURCE, "argument vector"); return 0; }
    while (skip--) e = first(k, e);
    for (uint32_t j = n; j; --j, e = first(k, e)) xs[j-1] = second(k, e);
    LeanTerm out = lean_vector(k, xs, n);
    if (xs != stack) free(xs);
    return out;
}

static LeanTerm concatenate(LeanKernel *k, LeanTerm a, LeanTerm b) {
    if (a == k->nil) return b;
    if (b == k->nil) return a;
    uint32_t m = width(k, a), n = width(k, b);
    if (n > UINT32_MAX-m) return 0;
    if (!m && !n) return k->nil;
    LeanTerm stack[16];
    LeanTerm *xs = m+n <= 16 ? stack : malloc((m+n)*sizeof(*xs));
    if (!xs) { lean_fail(k, LEAN_RESOURCE, "argument vector"); return 0; }
    for (uint32_t j = 0; j < m; ++j) xs[j] = part(k, a, j);
    for (uint32_t j = 0; j < n; ++j) xs[m+j] = part(k, b, j);
    LeanTerm out = lean_vector(k, xs, m+n);
    if (xs != stack) free(xs);
    return out;
}

static LeanTerm apply_arguments(LeanKernel *k, LeanTerm f, LeanTerm xs) {
    for (uint32_t j = 0; f && j < width(k, xs); ++j) f = app(k, f, part(k, xs, j));
    return f;
}

static LeanTerm projections(LeanKernel *k, LeanTerm family, LeanTerm obj, uint32_t n) {
    const LeanDecl *d = lean_find(k, family);
    if (!d || d->kind != LD_FAMILY || width(k, d->ctors) != 1) return 0;
    const LeanDecl *ctor = lean_find(k, part(k, d->ctors, 0));
    if (!ctor || ctor->kind != LD_CTOR || n > ctor->fields) return 0;
    if (!n) return k->nil;
    LeanTerm *xs = malloc(n*sizeof(*xs));
    if (!xs) { lean_fail(k, LEAN_RESOURCE, "field vector"); return 0; }
    for (uint32_t j = 0; j < n; ++j) xs[j] = projection(k, family, j, obj);
    LeanTerm out = lean_vector(k, xs, n);
    free(xs);
    return out;
}

static uint32_t interpret(Instance *, LeanTerm, TcTerm);

/* Calling a function binds parameters in the current lexical scope.
 * Descending into a Lean abstraction additionally extends the object
 * context. Only that second operation shifts captured terms. */
static uint32_t call(Instance *i, LeanTerm g, TcTerm fn, LeanTerm x, LeanTerm y) {
    BoundTerm a = {x, i->depth}, b = {y, i->depth};
    CettaProofBinding outer = {&a, i->bindings}, inner = {&b, &outer};
    Instance body = *i;
    body.bindings = y ? &inner : &outer;
    body.exposed = 0;
    TcTerm expr = proof_arg(&i->k->program, fn, 0);
    if (y) expr = proof_arg(&i->k->program, expr, 0);
    return interpret(&body, g, expr);
}

static LeanTerm fold(Instance *i, LeanTerm g, LeanTerm state, LeanTerm xs, TcTerm step) {
    LeanKernel *k = i->k;
    for (uint32_t j = 0; state && j < width(k, xs); ++j)
        state = k->status ? 0 : call(i, g, step, state, part(k, xs, j));
    return state;
}

static LeanTerm domain_after(LeanKernel *k, LeanTerm product, LeanTerm values) {
    uint32_t n = width(k, values);
    if (!n) return lean_domain_after(k, product, NULL, 0);
    LeanTerm stack[16], *xs = n <= 16 ? stack : malloc(n*sizeof(*xs));
    if (!xs) { lean_fail(k, LEAN_RESOURCE, "projections"); return 0; }
    for (uint32_t j = 0; j < n; ++j) xs[j] = part(k, values, j);
    LeanTerm out = lean_domain_after(k, product, xs, n);
    if (xs != stack) free(xs);
    return out;
}

/* The projection of the last earlier field that the rest mentions, if any. */
static LeanTerm last_mentioned(LeanKernel *k, LeanTerm path) {
    const LeanDecl *d = tag(k, path) == L_PROJ ? lean_find(k, first(k, path)) : NULL;
    const LeanDecl *ctor = d && d->kind == LD_FAMILY ? lean_find(k, part(k, d->ctors, 0)) : NULL;
    if (!ctor || index_of(k, second(k, path)) >= ctor->fields) return 0;
    uint32_t i = lean_last_mentioned(k, ctor, index_of(k, second(k, path)));
    return i == UINT32_MAX ? k->nil : LEAN_TUPLE(k, projection(k, d->name, i, third(k, path)));
}

LeanProof lean_program_apply(LeanKernel *k, LeanTerm ctx, LeanTerm x, LeanTerm parameter,
                             TcTerm fn, LeanTerm *force) {
    Instance i = {.k=k, .question=LP_WHNF, .a=x, .force=force};
    return call(&i, ctx, fn, parameter, 0);
}

static uint32_t interpret(Instance *i, LeanTerm g, TcTerm term) {
    LeanKernel *k = i->k;
    const CettaProofProgram *p = &k->program;
    LeanTerm a = i->a, b = i->b;
    unsigned op = proof_op(p, term);
    if (i->exposed == term) return i->proof;
    switch (op) {
    case F: return first(k, a);
    case G: return first(k, b);
    case X: return i->question == LP_PROJ || i->question == LP_CHECK || i->question >= LP_EXPOSE
                   ? a : second(k, a);
    case Y: return i->question >= LP_EXPOSE ? b : second(k, b);
    case P: case H: return i->left;
    case Q: return i->right;
    case NAT_SUCC: return mono(k, k->nat_succ);
    case PROP_TYPE: return k->prop;
    case A: return i->question == LP_CHECK ? b : domain(k, a);
    case C: return domain(k, b);
    case PROOF_VARIABLE: {
        const BoundTerm *x = proof_bound(p, i->bindings, term);
        if (!x || x->depth > i->depth) return lean_fail(k, LEAN_FAULT, "unbound operand");
        return x->depth == i->depth ? x->term : lift(k, x->term, i->depth - x->depth);
    }
    case PROOF_SCOPE: {
        Instance body = *i;
        ++body.depth;
        if (i->question == LP_ETA || i->question == LP_OFFSET) {
            body.a = lift(k, a, 1);
            return call(&body, g, term, var(k, 0), 0);
        }
        LeanTerm context = i->question == LP_LET ?
            define_local(k, g, domain(k, a), second(k, a)) : extend(k, g, domain(k, a));
        return call(&body, context, term, var(k, 0), 0);
    }
    case LEVEL_INDEX: case LEVEL_U: case LABEL: return first(k, a);
    case LEVELS: return second(k, a);
    case HAS_NATURALS: return lean_naturals_installed(k);
    case HAS_STRINGS: return lean_literal_type(k, a) != 0;
    case NAT_TYPE: return mono(k, k->nat);
    case STRING_TYPE: return lean_literal_type(k, a);
    }

    uint32_t u = interpret(i, g, proof_arg(p, term, 0));
    if (op == CHOOSE_TYPE) {
        if (k->status || (i->need && i->need->term) || (i->force && *i->force)) return 0;
        return interpret(i, g, proof_arg(p, term, u ? 1 : 2));
    }
    if (op == FIRST || op == EITHER)
        return u || k->status || (i->force && *i->force) ? u : interpret(i, g, proof_arg(p, term, 1));
    if (!u) return 0;
    switch (op) {
    case VARIABLE: case UNIVERSE: case CONSTANT: case LITERAL_TYPE: {
        LeanJustification why = op == VARIABLE ? LT_VAR : op == UNIVERSE ? LT_SORT :
                                op == CONSTANT ? LT_CONST : LT_LITERAL;
        return lean_issue(k, (LeanStep){why,0,g,a,u,{0}});
    }
    case LOCAL_TYPE: return lean_lookup(k, g, index_of(k, u), false);
    case MAKE_SORT: return sort(k, u);
    case LEVEL_SUCC: return succ(k, u);
    case NAME_OF: return tag(k, u) == L_CONST ? first(k, u) : 0;
    case LEVELS_OF: return tag(k, u) == L_CONST ? second(k, u) : 0;
    case ITERATE: return lean_head_closure(k, g, u, proof_arg(p, term, 1));
    case HEAD_STEP: return lean_program_head(k, g, u, true, i->force);
    case CONSTRUCTOR_WITNESS: {
        uint32_t n;
        const LeanDecl *d = declaration(k, lean_spine(k, u, &n));
        return d && d->kind == LD_CTOR ? lean_refl(k, g, u) : 0;
    }
    case CHANGED: return lean_step(k, u)->a != result(k, u);
    case HAS_K: case RECORD_ELIM: case AT_REC: case AT_QUOT: {
        uint32_t n;
        const LeanDecl *d = declaration(k, lean_spine(k, u, &n));
        if (!lean_saturated(d, n)) return 0;
        if (op == AT_QUOT) return d->kind == LD_QUOT;
        if (!lean_recursor_computes(k, d)) return 0;
        if (op == AT_REC) return 1;
        if (op == HAS_K) return d->singleton && d->rule_count == 1 && !d->rules[0].fields;
        return lean_record_elimination(k, d, second(k, lean_spine(k, u, &n)));
    }
    case MAY_UNFOLD: return lean_can_unfold(k, g, u, i->unfold, i->force);
    case AT_BETA:
        return tag(k, u) == L_APP && tag(k, first(k, u)) == L_LAM ? lean_derive(k, LP_BETA, g, u, 0) : 0;
    case USE_REC: {
        Instance rec = {.k=k, .question=LP_REC_HEAD, .a=u, .force=i->force};
        return interpret(&rec, g, p->answers[LP_REC_HEAD]);
    }
    case UNIQUE_PROOF: return lean_derive(k, LP_SINGLETON, g, u, 0);
    case EXPAND_RECORD: return lean_derive(k, LP_STRUCT, g, u, 0);
    case PROOF_FORM: return lean_proof_form(k, g, u);
    case POSITIVE_NUMERAL: return tag(k, u) == L_NAT && first(k, u) != small(k, 0);
    case ZERO_NUMERAL: return lean_zero_numeral(k, u);
    case ZERO_UNIT: {
        const LeanDecl *d = declaration(k, u);
        return d && (d->name == k->byte_get || lean_right_unit_zero(d->arithmetic));
    }
    case ADDITION: return lean_is_addition(k, u);
    case ARITHMETIC: {
        uint32_t n;
        const LeanDecl *op = declaration(k, lean_spine(k, u, &n));
        if (!op || !lean_natural_operation(k, op, n)) return 0;
        Instance calc = {.k=k, .question=n == 1 ? LP_UNARY : LP_BINARY, .a=u, .force=i->force};
        return interpret(&calc, g, p->answers[calc.question]);
    }
    case UNFOLD: return lean_derive(k, LP_DELTA, g, u, 0);
    case UNDER_APP: return lean_under_application(k, g, u, i->unfold, i->force);
    case B: case D: {
        LeanTerm abstraction = op == D ? b : i->question == LP_BETA ? first(k, a) : a;
        if (i->question == LP_BETA || i->question == LP_ZETA) return lean_open(k, abstraction, u);
        return u == var(k, 0) ? body_of(k, abstraction) : 0;
    }
    case INFER:
        if (i->need) {
            LeanProof known = lean_memo_get(k, &k->graph.inferred, lean_key(g, u));
            if (!known) *i->need = (Demand){g, u};
            return known;
        }
        return lean_infer(k, g, u);
    case TYPE_OF: case RIGHT: return result(k, u);
    case GIVEN: case REQUIRE_TYPE: case BOTH: return interpret(i, g, proof_arg(p, term, 1));
    case WHNF: return lean_demand_head(k, g, u, i->force);
    case OPERAND: return lean_operand(k, g, u, i->force);
    case DATA_HEAD: {
        uint32_t n;
        LeanTerm h = i->question == LP_REC_HEAD ? lean_spine(k, a, &n) : 0;
        const LeanDecl *rec = h && !k->version->evaluates_proof_major ? declaration(k, h) : NULL;
        if (rec && lean_eliminates_proof(k, rec, second(k, h))) return 0;
        return i->question == LP_FIELD_HEAD ? lean_field_head(k, g, u, i->force) :
                                               lean_data_head(k, g, u, i->force);
    }
    case DOMAIN: return tag(k, u) == L_PI ? domain(k, u) : 0;
    case IS_SORT: return tag(k, u) == L_SORT;
    case IS_PI: return tag(k, u) == L_PI;
    case PRESERVES: return lean_step(k, u)->directions & LE_FORWARD;
    case RECEIVER: return tag(k, u) == L_PROJ ? third(k, u) : 0;
    case EARLIER_FIELDS:
        return tag(k, u) == L_PROJ
            ? projections(k, first(k, u), third(k, u), index_of(k, second(k, u))) : 0;
    case LAST_MENTIONED: return last_mentioned(k, u);
    case IF_DATA: {
        LeanTerm sort = result(k, u);
        if (tag(k, sort) != L_SORT) return 0;
        return interpret(i, g, proof_arg(p, term, lean_gives_proofs_only(k, first(k, sort)) ? 2 : 1));
    }
    case CONSTRUCTOR: case ONLY_CASE: return lean_constructor(k, u, op == ONLY_CASE);
    case OPERATOR: {
        uint32_t n;
        return lean_spine(k, u, &n);
    }
    case FUNCTION: return tag(k, u) == L_APP ? first(k, u) : 0;
    case ARGUMENT: return tag(k, u) == L_APP ? second(k, u) : 0;
    case FOURTH: {
        uint32_t n;
        lean_spine(k, u, &n);
        return n >= 4 ? lean_arg(k, u, n-4) : 0;
    }
    case ARGUMENTS: case PARAMETERS: case FIELDS: case PREFIX: return arguments(k, u, op);
    case ONE: return LEAN_TUPLE(k, u);
    case LOCAL_VALUE:
        return tag(k, u) == L_VAR ? lean_lookup(k, g, index_of(k, first(k, u)), true) : 0;
    case TYPE_SCHEME: case BODY_SCHEME: {
        const LeanDecl *d = lean_reference(k, u);
        if (!d || (op == BODY_SCHEME && d->kind != LD_DEF)) return 0;
        return LEAN_TUPLE(k, d->params, op == TYPE_SCHEME ? d->type : d->value);
    }
    case AS_CTOR:
        if (tag(k, u) != L_NAT && (k->version->has_byte_arrays || tag(k, u) != L_STRING)) return u;
        /* fall through */
    case EXPAND_LITERAL: return lean_natural_reduce(k, u, true);
    case AS_QUOT_MK: {
        uint32_t n;
        LeanTerm h = lean_spine(k, u, &n);
        return n == 3 && tag(k, h) == L_CONST && first(k, h) == k->quot[1] ? u : 0;
    }
    case NAT_CASE:
        if (u == mono(k, k->nat_zero)) return interpret(i, g, proof_arg(p, term, 1));
        if (tag(k, u) == L_APP && first(k, u) == mono(k, k->nat_succ)) {
            LeanTerm body = interpret(i, g, proof_arg(p, term, 2));
            return body ? lean_term(k, tc_binder_substitute(k->binder, body, second(k, u))) : 0;
        }
        return 0;
    case AS_PROP: case AS_SORT: case AS_PI: case EXPOSE: {
        LeanQuestion q = op == AS_PROP ? LP_AS_PROP : op == AS_SORT ? LP_AS_SORT :
                         op == AS_PI ? LP_AS_PI : LP_EXPOSE;
        LeanProof out = lean_procedure(k, q, g, lean_step(k, u)->a, 0, u, 0);
        i->exposed = term;
        i->proof = out;
        return i->proof;
    }
    case BETA_STEP: case ZETA_STEP:
        return lean_issue(k, (LeanStep){op == BETA_STEP ? LE_BETA : LE_ZETA, 0, g, a, u, {0}});
    case LOCAL_STEP: case DELTA_STEP: case LITERAL_STEP: {
        LeanJustification why = op == LOCAL_STEP ? LE_LOOKUP : op == DELTA_STEP ? LE_DELTA : LE_LITERAL;
        return a == u ? 0 : lean_issue(k, (LeanStep){why, 0, g, a, u, {0}});
    }
    }

    uint32_t v = interpret(i, g, proof_arg(p, term, 1));
    if (!v) return 0;
    switch (op) {
    case BY_OFFSET: return lean_procedure(k, LP_OFFSET, g, u, 0, v, 0);
    case SELECT: case RETARGET: case BY_CASE: case USE_QUOT: {
        LeanQuestion q = op == SELECT ? LP_FIELD : op == RETARGET ? LP_REBUILD :
                         op == BY_CASE ? LP_IOTA : LP_QUOT;
        return lean_procedure(k, q, g, u, 0, v, 0);
    }
    case SAME_NAME: return tag(k, u) == L_CONST && tag(k, v) == L_CONST && first(k, u) == first(k, v);
    case SAME_PROJECTION: return tag(k, u) == L_PROJ && tag(k, v) == L_PROJ &&
                                 first(k, u) == first(k, v) && second(k, u) == second(k, v);
    case EQUAL_LEVELS: {
        if (tag(k, u) == L_SORT && tag(k, v) == L_SORT)
            return lean_propose_level_eq(k, first(k, u), first(k, v));
        if (tag(k, u) != L_CONST || tag(k, v) != L_CONST) return 0;
        LeanTerm xs = second(k, u), ys = second(k, v);
        if (width(k, xs) != width(k, ys)) return 0;
        for (uint32_t j = 0; j < width(k, xs); ++j)
            if (!lean_propose_level_eq(k, part(k, xs, j), part(k, ys, j))) return 0;
        return 1;
    }
    case SORT_EQ: case CONST_EQ:
        return lean_issue(k, (LeanStep){op == SORT_EQ ? LE_SORT : LE_CONST,0,g,u,v,{0}});
    case FIELD_EQ: {
        LeanProof obj = interpret(i, g, proof_arg(p, term, 2));
        return obj ? lean_issue(k, (LeanStep){LE_PROJ,0,g,u,v,{obj}}) : 0;
    }
    case MAKE_LAM: return lam(k, u, v);
    case MAKE_APP: return app(k, u, v);
    case ETA_STEP: case RECORD_ETA:
        return a == v ? 0 : lean_issue(k, (LeanStep){op == ETA_STEP ? LE_ETA : LE_STRUCT,0,g,a,v,{u}});
    case IRREL: {
        LeanProof rhs = interpret(i, g, proof_arg(p, term, 2));
        if (!rhs) return 0;
        LeanProof common = interpret(i, g, proof_arg(p, term, 3));
        if (!common) return 0;
        return lean_issue(k, (LeanStep){LE_IRREL,0,g,lean_step(k,v)->a,lean_step(k,rhs)->a,{v,rhs,common,u}});
    }
    case PROJECTIONS: {
        const LeanDecl *ctor = declaration(k, lean_constructor(k, u, false));
        return ctor ? projections(k, ctor->family, v, ctor->fields) : 0;
    }
    case CTOR_TYPE:
        return tag(k, u) == L_PROJ
            ? lean_constructor_type(k, v, first(k, u), index_of(k, second(k, u))) : 0;
    case DOMAIN_AFTER: return domain_after(k, u, v);
    case FOLD: return fold(i, g, u, v, proof_arg(p, term, 2));
    case APPEND: return concatenate(k, u, v);
    case TWO: return LEAN_TUPLE(k, u, v);
    case OPEN_ALL: return lean_open_arguments(k, u, v);
    case METHOD_SCHEME: {
        const LeanDecl *d = lean_find(k, u);
        const LeanEquation *eq = lean_recursor_computes(k, d) ? lean_method(d, v) : NULL;
        return eq ? LEAN_TUPLE(k, d->params, eq->value) : 0;
    }
    case AT_LEVELS: return lean_instantiate(k, first(k, u), part(k, u, 0), v);
    case NEW_RECEIVER:
        return tag(k, u) == L_PROJ ? projection(k, first(k, u), index_of(k, second(k, u)), v) : 0;
    case FIELD_AT:
        return tag(k, u) == L_PROJ ? part(k, v, index_of(k, second(k, u))) : 0;
    case PRIMITIVE: return lean_natural_reduce(k, apply_arguments(k, u, v), false);
    case IOTA_STEP: case QUOT_STEP: case FIELD_STEP: case COMPUTE_ONE: case COMPUTE_TWO: case OFFSET_STEP: {
        LeanJustification why = op == IOTA_STEP ? LE_IOTA : op == QUOT_STEP ? LE_QUOT :
            op == FIELD_STEP ? LE_FIELD : op == OFFSET_STEP ? LE_OFFSET : LE_COMPUTE;
        LeanProof right = op == COMPUTE_TWO ? interpret(i, g, proof_arg(p, term, 2)) : 0;
        if (a == u || (op == COMPUTE_TWO && !right)) return 0;
        if (op == FIELD_STEP && k->version->has_byte_arrays && tag(k, result(k, v)) == L_STRING) {
            right = lean_encoding_proof(k, result(k, v));
            if (!right) return 0;
        }
        return lean_issue(k, (LeanStep){why,0,g,a,u,{v,right}});
    }
    case CHECK: {
        Instance goal = {.k=k, .question=LP_CHECK, .a=u, .b=v, .need=i->need};
        return interpret(&goal, g, p->answers[LP_CHECK]);
    }
    case COMPARE:
        if (i->question == LP_APP_EQ && i->left) {
            const LeanStep *prefix = lean_step(k, i->left);
            if (prefix && prefix->context == g && prefix->a == u && prefix->b == v)
                return i->left;
        }
        return lean_compare(k, g, u, v);
    case INSTANTIATE: return tag(k, u) == L_PI ? lean_open(k, u, v) : 0;
    case SAME_EXPR: return u == v;
    case CONVERT: return lean_procedure(k, LP_TRANSPORT, g, lean_step(k, u)->a, 0, u, v);
    case COERCE: case COERCE_AT: {
        LeanProof formation = op == COERCE_AT ? interpret(i, g, proof_arg(p, term, 2)) : 0;
        if (op == COERCE_AT && !formation) return 0;
        return lean_issue(k, (LeanStep){LT_CONV,0,g,lean_step(k,u)->a,result(k,v),{u,v,formation}});
    }
    case PROJECT: {
        LeanTerm type = interpret(i, g, proof_arg(p, term, 2));
        return type ? lean_issue(k, (LeanStep){LT_PROJ,0,g,a,type,{u,v}}) : 0;
    }
    case PROJECT_PROOF: {
        LeanProof field = interpret(i, g, proof_arg(p, term, 2));
        if (!field) return 0;
        LeanTerm xs = interpret(i, g, proof_arg(p, term, 3));
        if (!xs || width(k, xs) > 1) return 0;
        LeanProof prior = 0;
        if (width(k, xs)) {
            prior = call(i, g, proof_arg(p, term, 4), part(k, xs, 0), 0);
            if (!prior) return 0;
        }
        LeanTerm type = lean_step(k, field)->a;
        return lean_issue(k, (LeanStep){LT_PROJ,0,g,a,type,{u,v,field,prior}});
    }
    case APPLY: {
        LeanProof arg = interpret(i, g, proof_arg(p, term, 2));
        return arg ? lean_issue(k, (LeanStep){LT_APP,0,g,a,u,{v,arg}}) : 0;
    }
    case ABSTRACT:
        return lean_issue(k, (LeanStep){LT_LAM,0,g,a,pi(k,domain(k,a),result(k,v)),{u,v}});
    case PRODUCT: {
        if (tag(k, result(k, u)) != L_SORT || tag(k, result(k, v)) != L_SORT) return 0;
        LeanTerm level = lean_propose_product(k, first(k, result(k, u)), first(k, result(k, v)));
        return lean_issue(k, (LeanStep){LT_PI,0,g,a,sort(k,level),{u,v}});
    }
    case DEFINE: {
        LeanProof body = interpret(i, g, proof_arg(p, term, 2));
        if (!body) return 0;
        LeanTerm type = lean_term(k, tc_binder_substitute(k->binder, result(k, body), second(k, a)));
        return lean_issue(k, (LeanStep){LT_LET,0,g,a,type,{u,v,body}});
    }
    case APP_EQ: case LAM_EQ: case PI_EQ: {
        LeanJustification why = op == APP_EQ ? LE_APP : op == LAM_EQ ? LE_LAM : LE_PI;
        return lean_issue(k, (LeanStep){why,0,g,a,b,{u,v}});
    }
    default: return 0;
    }
}

LeanProof lean_derive(LeanKernel *k, LeanQuestion question, LeanTerm ctx, LeanTerm a, LeanTerm b) {
    return lean_procedure(k, question, ctx, a, b, 0, 0);
}

LeanProof lean_program_head(LeanKernel *k, LeanTerm g, LeanTerm x, bool unfold, LeanTerm *force) {
    if (!x || !lean_tick(k)) return 0;
    switch (tag(k, x)) {
    case L_VAR: return lean_derive(k, LP_LOOKUP, g, x, 0);
    case L_LET: return lean_derive(k, LP_ZETA, g, x, 0);
    case L_CONST: return unfold ? lean_derive(k, LP_DELTA, g, x, 0) : 0;
    case L_PROJ: case L_APP: {
        LeanQuestion q = tag(k, x) == L_APP ? LP_APP_HEAD : LP_FIELD_HEAD;
        Instance i = {.k=k, .question=q, .a=x, .unfold=unfold, .force=force};
        return interpret(&i, g, k->program.answers[q]);
    }
    default: return 0;
    }
}

LeanProof lean_procedure(LeanKernel *k, LeanQuestion question, LeanTerm ctx, LeanTerm a, LeanTerm b,
                         LeanProof first, LeanProof second) {
    if (!a || k->status) return 0;
    Instance i = {.k=k, .question=question, .a=a, .b=b, .left=first, .right=second};
    return interpret(&i, ctx, k->program.answers[question]);
}

/* Each open call identifies its next missing judgment. Keep the chain
 * of demands on the heap, independent of the depth of the source. When
 * it resumes, an occurrence finds the checked premise in the graph. */
LeanProof lean_synthesize(LeanKernel *k, LeanTerm ctx, LeanTerm term) {
    static const LeanQuestion method[] = {
        [L_VAR]=LP_VAR, [L_SORT]=LP_SORT, [L_CONST]=LP_CONST, [L_APP]=LP_APP,
        [L_PI]=LP_PI, [L_LAM]=LP_LAM, [L_LET]=LP_LET, [L_PROJ]=LP_PROJ,
        [L_NAT]=LP_NAT, [L_STRING]=LP_STRING, [L_BYTES]=LP_STRING
    };
    Demand *stack = NULL;
    size_t size = 0, capacity = 0;
    Demand goal = {ctx, term};
    LeanProof answer = 0;
    while (lean_tick(k)) {
        LeanTerm g = goal.context, a = goal.term;
        LeanTag op = tag(k, a);
        if (op < L_VAR || op > L_BYTES) break;
        Demand next = {0};
        LeanProof proof;
        if (g != k->nil && tc_locally_closed(k->terms, a) == TC_DECIDED_ADMITTED) {
            LeanProof p = lean_memo_get(k, &k->graph.inferred, lean_key(k->nil, a));
            if (!p) next = (Demand){k->nil, a};
            proof = p ? lean_issue(k, (LeanStep){LT_WEAKEN,0,g,a,result(k,p),{p}}) : 0;
        } else {
            proof = g != k->nil ? lean_reuse_typing(k, g, a) : 0;
            if (!proof) {
                Instance i = {.k=k, .question=method[op], .a=a, .need=&next};
                proof = interpret(&i, g, k->program.answers[i.question]);
            }
        }
        if (next.term) {
            if (!lean_reserve(k, (void **)&stack, &capacity, size+1, sizeof(*stack))) break;
            stack[size++] = goal;
            goal = next;
            continue;
        }
        if (!proof || !lean_justify(k, proof, g, a, result(k, proof)) ||
            !lean_remember_typing(k, g, a, proof)) break;
        if (!size) { answer = proof; break; }
        goal = stack[--size];
    }
    free(stack);
    return answer;
}
