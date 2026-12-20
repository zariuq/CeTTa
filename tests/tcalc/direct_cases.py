"""Questions whose answers depend on scoped premises, collections or supplied facts."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Case:
    label: str
    question: str
    facts: str = ""
    refused: str = ""
    negative_only: bool = False
    citations: tuple[str, ...] = ()
    witness: str = ""
    premise: str = ""
    extent: str = ""


def composed_numeral():
    """ComposedTranslationReplay.lean uses different symbols for the numeral and zero."""
    zero = '("Tm.named" ("nm.o" ("nm.nil")))'
    numeral = '("Tm.named" ("nm.i" ("nm.nil")))'
    names = (f'("lm.names" ("lm.names-a" {zero} {zero} {zero} {zero}) '
             f'("lm.names-b" {zero} {zero} {zero} {zero}) '
             f'("lm.names-c" {zero} {zero} {zero} {numeral} {zero}))')
    reading = f'("lm.ctx" {names} ("nat.z") ("nat.z") ("lxs.nil"))'
    source = f'("m2mg.expr" ("l2le.nil") {reading} ("m2le.nil") ("ma.nat" ("nat.z")))'
    return Case("M2MG-EXPR", f'(prove "Tm" {source} ~> ("Tm.app" {numeral} {zero}))',
                refused=f'(prove "Tm" {source} ~> ("Tm.app" {zero} {numeral}))',
                citations=("M2L-E-NAT", "L2LE-NAT", "READ", "READ-NAT", "LITERAL-Z"))


def vector_lookup():
    first = '("InputRelation" ("Relation" ("QualifiedName" ((Vec "DlIdentifier")))))'
    second = first.replace("InputRelation", "OutputRelation")
    return Case("Later", f'(prove "DlStatement" ("LookupFact" {first} {second}) ~> {second})',
                refused=f'(prove "DlStatement" ("LookupFact" {first}) ~> {second})')


def execute():
    source = '((Free "State") "before")'
    firing = '((Free "Firing") "action")'
    target = '((Free "State") "after")'
    return Case("Execute", f'(prove "Proc" ("Request" {source} {firing}) ~> ("At" {target}))',
                f'(relation-table "prepared" (sorts "State" "Firing" "State") (tuple {source} {firing} {target}))\n'
                f'(relation-table "permitted" (sorts "State" "Firing") (tuple {source} {firing}))',
                f'(prove "Proc" ("Request" {target} {firing}) ~> ("At" {target}))')


def nested(name, condition):
    return Case(name, '(prove "Workflow" ("Flow" ("Tokens" ("A") ("B"))) ~> ("Flow" ("Tokens" ("B") ("B"))))',
                condition, '(prove "Workflow" ("Flow" ("Tokens" ("B"))) ~> ("Flow" ("Tokens" ("B") ("B"))))')


def fresh(sort):
    x = f'((Free "{sort}") "x")'
    y = f'((Free "{sort}") "y")'
    return Case("Apart", f'(prove "{sort}" ("Pair" {x} {y}) ~> ("Ok"))',
                refused=f'(prove "{sort}" ("Pair" {x} {x}) ~> ("Ok"))')


def ground_rule():
    a = '((Free "DlGroundAtomData") "premise")'
    b = '((Free "DlGroundAtomData") "conclusion")'
    ident = '((Free "DlClauseOrdinal") "index") ((Free "DlGrounding") "assignment")'
    body = f'("GroundBody" ((Vec "DlGroundAtomData") {a} {a}))'
    rule = f'("GroundRule" {ident} {b} {body})'
    known = f'("FactStore" ((HashSet "DlGroundAtomData") {a}))'
    result = f'("GroundApplied" ("GroundKey" {ident} {body}) ("FactStore" ((HashSet "DlGroundAtomData") {a} {b})))'
    claim = f'(prove "DlInference" ("ApplyGround" {rule} {known}) ~> {result})'
    return Case("ApplyInstance", claim, refused=claim.replace(known, '("FactStore" ((HashSet "DlGroundAtomData")))'))


def variable():
    bindings = '(binding @0 "Expr") (binding @1 "Expr")'
    assumption = '(given (lookup @1 @0))'
    context = f'(context {assumption} (binding @1 "Expr") (binding @0 "Expr"))'
    proof = (f'(derivation (assumption (sequent 1 (arguments @1 @0) arguments {context}) 1) '
             f'(inference (sequent 0 (arguments @1 @1 @0) arguments {context}) 0 '
             '(fresh 2 0) (parents 1) (reads) (members)))')
    return Case("Var", f'(read-sequent (context {bindings} {assumption}) {proof})',
                refused=f'(read-sequent (context {bindings}) {proof})')


def conversion(label, sort, left, right, *, explicit=False, facts=""):
    goal = f'(prove "{sort}" {left} = {right})'
    witness = f'(witness (forward "{label}" (at) {right}))' if explicit else ""
    return Case(label, goal, facts, witness=witness)


def exchange(label, *, guarded=False):
    left = '("Par" ("Nu" (x. ("Nu" (y. ("Out" y x))))) ("Nil"))'
    right = left.replace('"Out" y x', '"Out" x y')
    facts = '(relation-table "allowed" (sorts "Proc") (tuple ("Nil")))' if guarded else ""
    return conversion(label, "Proc", left, right, facts=facts)


# The default entries of these two raw syntax examples are deliberately
# checked as negative inputs to the sorted reader as well.
TYPED_ENTRIES = {
    "fixtures/modules/gslt/AllOk.module": ("Scoped", (
        Case("AllUnder", '(prove "Term" ("All" (a. ("Items" a ("Zero")))) ~> ("Ok"))',
             premise='(scope (sorts "Term") (x. (step "Term" x ("Ok"))))',
             refused='(prove "Term" ("All" (a. ("Items" a ("Succ" ("Zero"))))) ~> ("Ok"))'),
        Case("AllOk", '(prove "Term" ("Check" ("Items" ("Zero") ("Zero"))) ~> ("Ok"))',
             refused='(prove "Term" ("Check" ("Items" ("Zero") ("Succ" ("Zero")))) ~> ("Ok"))'),
        Case("AllOk", '(prove "Term" ("Check" ("Items")) ~> ("Ok"))'))),
    "fixtures/modules/gslt/Chains.module": ("Application", (
        Case("Beta2", '(prove "Term" ("App2" ("Lam2" (x. (y. ("Pair" x y)))) ("A") ("B")) ~> ("Pair" ("A") ("B")))',
             refused='(prove "Term" ("App2" ("Lam2" (x. (y. ("Pair" x y)))) ("A") ("B")) ~> ("Pair" ("B") ("A")))'),
        Case("ObjectApp", '(prove "Term" ("Invoke" ("A") ("B")) ~> ("App" ("A") ("B")))',
             refused='(prove "Term" ("Invoke" ("A") ("B")) ~> ("App" ("B") ("A")))'))),
}


CASES = {
    # These rules need a provider or a dependent sort to have a closed observation.
    "fixtures/modules/ordered/Conversion": Case(
        "Parent", '(prove "T" ("B") ~> ("A"))',
        '(relation-table "known" (sorts "T") (tuple ("A")))',
        '(prove "T" ("B") ~> ((Free "T") "other"))', citations=("Use",),
        witness='(witness (rewrite "Parent" (at) ("A") (premises (step "T" ("A") ("B") '
                '(witness (rewrite "Use" (at) ("B") (premises (fact "known" (sorts "T") '
                '(tuple ("A"))))))))))'),
    "fixtures/modules/ordered/ConversionInterface": Case(
        "Use", '(prove "T" ("A") ~> ("B"))',
        '(relation-table "known" (sorts "T") (tuple ("A")))',
        '(prove "T" ((Free "T") "other") ~> ("B"))'),
    "fixtures/modules/ordered/ConvertedJobs": Case(
        "Launch", '(prove "T" ("Begin") ~> ("End"))',
        '(relation-table "known" (sorts "T") (tuple ("A")))',
        '(prove "T" ("Begin") ~> ("B"))'),
    "fixtures/modules/ordered/ConvertedPhases": Case(
        "Early", '(prove "T" ("Start") ~> ("Between"))',
        '(relation-table "ready" (sorts "T") (tuple ("Twin" ("Seed") ("Seed"))))',
        '(prove "T" ("Start") ~> ("Stop"))'),
    "fixtures/modules/ordered/DependentRows": Case(
        "Here", '(prove "Nat" ("Zero") ~> ("Succ" ("Zero")))',
        '(relation-table "mark" (sorts "Nat") (tuple ("Zero")) (tuple ("Zero")))',
        '(prove "Nat" ("Succ" ("Zero")) ~> ("Zero"))'),
    "fixtures/modules/ordered/IndexedScopes": Case(
        "Tag", '(canonical (Pi "Nat" (n. ("TagValue" n))) (i. ("Tag" i)))',
        refused='(canonical (Pi "Nat" (n. ("TagValue" n))) (i. ("Tag" ("Zero"))))'),
    "fixtures/modules/ordered/LocalLaws": Case(
        "Under", '(prove "T" ("Start") ~> ("Pending"))',
        '(relation-table "mark" (sorts "T") (tuple ("Box" (x. ("Tie" x ("Resume"))))))\n'
        '(relation-table "recorded" (sorts "T"))\n(relation-table "trigger" (sorts "T"))',
        '(prove "T" ("Start") ~> ("Start"))'),
    "fixtures/modules/ordered/QueryIndices": Case(
        "Call", '(prove "Nat" ("Zero") ~> ("Succ" ("Zero")))',
        '(relation-table "mark" (sorts "Nat" ("TagValue" ("Zero"))) (tuple ("Zero") ("Tag" ("Zero"))))',
        '(prove "Nat" ("Zero") ~> ("Zero"))'),
    "fixtures/modules/ordered/QueryPorts": Case(
        "Grant", '(prove "T" ("Run" ("A") ("Blue")) ~> ("Out" ("Blue")))',
        '(relation-table "want" (sorts "T" "Tag") (tuple ("A") ("Blue")))',
        '(prove "T" ("Run" ((Free "T") "other") ("Blue")) ~> ("Out" ("Blue")))'),
    "module/LeanKernel": Case(
        "E-SPINE",
        '(prove ("Pair" ("Expr") ("Exprs")) ("e.spine" ("e.app" ("e.sort" ("lv.zero")) '
        '("e.bvar" ("nat.z"))) ("es.nil")) ~> ("pr.mk" ("Expr") ("Exprs") ("e.sort" ("lv.zero")) '
        '("es.cons" ("e.bvar" ("nat.z")) ("es.nil"))))',
        refused='(prove ("Pair" ("Expr") ("Exprs")) ("e.spine.k" ("bool.f") ("e.sort" ("lv.zero")) '
                '("es.nil")) ~> ("pr.mk" ("Exprs") ("Expr") ("es.nil") ("e.sort" ("lv.zero"))))',
        citations=("E-SPINE-K-APP", "E-SPINE-K-OTHER")),
    # Give a citation even when computation alone would prove the equation.
    "module/BinaryCollectionJoin": conversion("Monoid:equation:1", "Item",
        '("Word" ((Free "Item") "x") ("One"))', '((Free "Item") "x")', explicit=True),
    "fixtures/equation_images": conversion("Unfold", "Term", '("Fold" ("Seed"))', '("Seed")'),
    "fixtures/modules/gslt/ConditionalExchange": exchange("Exchange", guarded=True),
    "fixtures/modules/gslt/ExchangeBesideRest": exchange("ExchangeBesideRest"),
    "fixtures/modules/gslt/Inferred": conversion("Drop", "T", '("F" ("Zero"))', '("Zero")'),
    "fixtures/modules/gslt/Lets": conversion("Unfold", "Proc",
        '("Let" ("One") (x. ("Pair" x ("One"))))', '("Pair" ("One") ("One"))'),
    "fixtures/modules/gslt/refused_equation_sort": conversion(
        "Empties", "Items", '("Items")', '("Items")', explicit=True),
    "fixtures/modules/gslt/refused_equation_unbound": conversion("Junk", "T",
        '("F" ((Free "T") "a"))', '("F" ((Free "T") "a"))', explicit=True),
    "module/CollectionNestedGuardedPetri": nested("ConsumeA", '(relation-table "permit" (sorts) (tuple))'),
    "module/CollectionNestedInputPetri": nested(
        "ConsumeA", '(relation-table "inspect" (sorts (HashBag "Place")) (tuple ((HashBag "Place") ("B"))))'),
    "module/CollectionNestedOutputPetri": Case(
        "ChooseA", '(prove "Workflow" ("Flow" ("Tokens" ("A") ("B"))) ~> ("Flow" ("Tokens" ("B"))))',
        '(relation-table "choose" (sorts "Marking" "Marking") '
        '(tuple ("View" ((HashBag "Place") ("B")) ("B")) ("View" ((HashBag "Place") ("B")) ("B"))))',
        '(prove "Workflow" ("Flow" ("Tokens" ("A"))) ~> ("Flow" ("Tokens" ("B"))))'),
    "module/CollectionQuantifiedWorkflow": Case(
        "Nested", '(prove "Term" ("NestedWrap" ("Zero") ("Vector" ("Zero") ("Zero"))) ~> ("Accept" ("Zero") ("Zero")))',
        '(relation-table "share" (sorts "Term" "Term") (tuple ("Witness" ("Zero")) ("Witness" ("Zero"))))',
        '(prove "Term" ("NestedWrap" ("Zero") ("Vector" ("Successor" ("Zero")))) ~> ("Accept" ("Zero") ("Zero")))'),
    "module/DatalogIRJoin": vector_lookup(),
    "module/DatalogIRLookup": vector_lookup(),
    "module/NetworkBackpressure": execute(),
    "module/tcalc": execute(),
    "module/controls/ScopedPremises": Case(
        "ReadBody", '(prove "Term" ("Box" (x. ("Touch" x))) ~> ("Keep" (x. ("Ok"))))',
        refused='(prove "Term" ("Box" (x. ("Touch" x))) ~> ("Keep" (x. ("Touch" x))))'),
    "module/gold/SouffleDatalog/Core": ground_rule(),
    "module/gold/SouffleDatalog/GroundKernel": ground_rule(),
    "module/gold/SouffleDatalog/ScalarRealization": ground_rule(),
    "fixtures/carrier_growth": Case(
        "Select", '(prove "Proc" ("Par" ("Ready") ("Choice" ((HashBag "Guard") ("Mark") ("Quiet"))) ("Ready")) '
        '~> ("Record" ((HashBag "Proc") ("Ready")) ((HashBag "Guard") ("Quiet"))))'),
    "fixtures/freshness_premises": Case(
        "Apart", '(prove "Term" ("Pair" ((Free "Name") "x") ("Var" ((Free "Name") "y"))) ~> ("Ok"))',
        refused='(prove "Term" ("Pair" ((Free "Name") "x") ("Var" ((Free "Name") "x"))) ~> ("Ok"))'),
    "fixtures/modules/gslt/Fresh": fresh("T"),
    "fixtures/modules/gslt/GuardedPermutingRule": Case(
        "Exchange", '(prove "Proc" ("Start" ("Key") ("Nu" (x. ("Nu" (y. ("Out" y x)))))) '
        '~> ("Result" ("Nu" (y. ("Nu" (x. ("Out" y x)))))))',
        '(relation-table "Allowed" (sorts "Proc") (tuple ("Key")))',
        '(prove "Proc" ("Start" ("Key") ("Nu" (x. ("Nu" (y. ("Out" y x)))))) '
        '~> ("Result" ("Nu" (y. ("Nu" (x. ("Out" x y)))))))'),
    "fixtures/modules/gslt/Queried": Case(
        "Jump", '(prove "State" ("At" ("N1")) ~> ("At" ("N3")))',
        '(relation-table "edge" (sorts "Node" "Node") (tuple ("N1") ("N2")) (tuple ("N2") ("N3")))',
        '(prove "State" ("At" ("N3")) ~> ("At" ("N1")))'),
    "fixtures/modules/cek/RestrictedVector": Case(
        "Vector", '(prove "Proc" ("Start" ("Nu" (x. ("Nu" (y. ("Packed" y x)))))) '
        '~> ("Result" ("Nu" (x. ("Nu" (y. ("Packed" y x)))))))',
        refused='(prove "Proc" ("Start" ("Nu" (x. ("Nu" (y. ("Packed" y x)))))) '
        '~> ("Result" ("Nu" (x. ("Nu" (y. ("Packed" x y)))))))'),
    # The agenda strategy requires premises of the form Proves(p) ~> Yes.
    # The unrestricted rule can also ask for a step between propositions.
    "fixtures/modules/control/refused_agenda_bad_premise": Case(
        "Bad", '(prove "Judgment" ("Proves" ("P")) ~> ("Yes"))',
        premise='(step "Prop" ("P") ("P"))'),
    "fixtures/argument_search": Case(
        "ChooseArgument", '(prove "Prop" ("Argument" ("C")) ~> ("Yes"))',
        citations=("ChooseArgument", "Beta")),
    "fixtures/sort_scope": Case(
        "Apply", '(prove "Item" ("Map" ("Item") ("Red") (a. ("Id" ("Item") a))) ~> ("Red"))',
        refused='(prove "Item" ("Map" ("Item") ("Red") (a. ("Id" ("Item") ("Red")))) ~> ("Red"))'),
    "fixtures/scoped_equations": Case(
        "Agree", '(prove "T" ("Same" ("Bind" (x. x)) ("Bind" (y. y))) ~> ("Bind" (w. w)))',
        refused='(prove "T" ("Same" ("Bind" (x. x)) ("Bind" (y. ("A")))) ~> ("Bind" (w. w)))'),
    "fixtures/scoped_guards": Case(
        "Mixed", '(prove "T" ("Mix" (x. (y. ("Pair" x y)))) ~> ("Send" (u. (v. ("Pair" v u)))))',
        '(relation-table "both" (sorts "T") (tuple ("Pair" ("Nu" (u. ("Pair" u u))) ("Send" (v. (w. ("Pair" v w)))))))',
        '(prove "T" ("Mix" (x. (y. ("Pair" x ("A"))))) ~> ("Send" (u. (v. ("Pair" v u)))))'),
    "fixtures/spine_calls": Case(
        "Later", '(prove "T" ("Keep" (x. (y. y))) ~> ("A"))',
        refused='(prove "T" ("Keep" (x. (y. x))) ~> ("A"))', citations=("Later", "Return", "Agree")),
    "fixtures/scoped_premises": Case(
        "Request", '(prove "State" ("InName" (a. ("InValue" (b. ("Want" a b))))) '
        '~> ("InName" (a. ("InValue" (b. ("Done" a b))))))', '(relation-table "Enabled" (sorts) (tuple))'),
    "fixtures/modules/reach": Case(
        "reach-step", '(prove "Node" ("n:reach" ("n:a")) ~> ("n:c"))',
        '(relation-table "edge" (sorts "Node" "Node") (tuple ("n:a") ("n:b")) (tuple ("n:b") ("n:c")))'),
    "fixtures/modules/refused_relation_stage": Case(
        "r", '(prove "Node" ("n:g" ("n:a")) ~> ("n:a"))',
        '(relation-table "r/1" (sorts "Node" "Node") (tuple ("n:a") ("n:a")))'),
    "fixtures/modules/refused_relation_demand": Case(
        "g-r", '(prove "Node" ("n:g" ("n:a")) ~> ("n:a"))',
        '(relation-table "demand" (sorts "Node") (tuple ("n:a")))'),
    "fixtures/judgment_apartness": Case("TwoNames", "(derive scoped)"),
    "fixtures/judgment_telescopes": Case("Scoped", "(derive scoped)"),
    "fixtures/freshness_scopes": Case(
        "DropFree", '(prove "Term" ("Free" ((Free "Name") "a") ("Var" ((Free "Name") "b"))) '
        '~> ("Lam" (x. ("Var" ((Free "Name") "b")))))',
        refused='(prove "Term" ("Free" ((Free "Name") "a") ("Var" ((Free "Name") "a"))) '
        '~> ("Lam" (x. ("Var" ((Free "Name") "a")))))'),
    "fixtures/application_roles": Case(
        "Explicit", '(prove "Term" ("Body" ("Lam" (u. ("Var" u))) ("B")) ~> ("Var" ("B")))',
        refused='(prove "Term" ("Body" ("Lam" (u. ("Var" u))) ("B")) ~> ("Var" ("A")))'),
    "fixtures/modules/gslt/ScopedCollectionJudgments": Case(
        "First", '(derive (early ("Par" ("A"))))'),
    "fixtures/modules/gslt/TypedCollectionArguments": Case(
        "Ask", '(derive (prove (sorts "D" "P") ("DoneD") ~> ("DoneP")))'),
    "fixtures/modules/gslt/ScopedCollections": Case(
        "Comm", '(prove "P" ("Par" ("A") ("B")) ~> ("Par" ("C")))',
        refused='(prove "P" ("Save" ("A") ("B")) ~> ("Save" ("C")))'),
    "fixtures/calculator/fixtures/cond_built_bag_judgment": Case(
        "RBagRev", '(derive (prove "Ans" ("ChkBagRev" ("A")) ~> ("Done")))',
        refused='(prove "Ans" ("ChkBagRev" ("B")) ~> ("Done"))'),
    "fixtures/collection_conditions": Case(
        "Reversed", '(derive (prove "T" ("Flip" ("A")) ~> ("Done")))'),
    "fixtures/conditional_conversion": Case(
        "Finish", '(derive (prove "T" ("Cold") ~> ("Done")))'),
    "fixtures/guarded_transport": Case("Nested", "(derive nested)"),
    "fixtures/judgment_search": Case("First", '(derive (path ("Start") ("Right")))'),
    "fixtures/judgment_collections": Case("Use", '(derive (ready) (suggest ("Members") ("Bag")))'),
    "fixtures/judgment_assumptions": Case("Together", '(derive (together) (suggest ("Left") ("Right")))'),
    "fixtures/theory_maps": Case("EvenTwice", '(derive even ("Twice" ("Zero")))'),
    "fixtures/hypothetical_conversion": Case(
        "Under", '(derive lifted ("Box" (x. ("Alias" x))) ("Box" (x. x)))'),
    "fixtures/indexed_carriers": Case(
        "Combine", '(derive (both) (shared))', citations=("Give",)),
    "fixtures/formation_profiles": Case(
        "Product", '(derive (typing ("Pi" ("Sort" ("Type")) (a. ("Sort" ("Type")))) ("Sort" ("Kind"))) (shared))',
        citations=("Universe", "ProductOverKinds")),
    "fixtures/logical_framework/dependent": Case(
        "Abstraction", '(derive typing ("Lam" ("Const" ("Nat")) (n. n)) '
        '(out ("Pi" ("Const" ("Nat")) (n. ("Const" ("Nat"))))))'),
    "fixtures/modules/cek/NonDescendingRequest": Case(
        "Again", '(prove "Term" ("Wrap" ("Ok")) ~> ("Ok"))', negative_only=True),
    "fixtures/modules/refused_unbound": Case(
        "next-any", '(prove "Node" ("n:next" ("n:a")) ~> ((Free "Node") "w"))',
        refused='(prove "Node" ("n:next" ("n:a")) ~> ((Free "Node") "z"))'),
    "fixtures/internal_conversion": Case(
        "Plain", '(prove "Term" ("Literal") ~> ("Done"))',
        refused='(prove "Term" ("Ask") ~> ("Done"))', citations=("Plain", "Fire")),
    "fixtures/reply_matching": Case(
        "Select", '(prove "Term" ("Eligible") ~> ("B"))',
        refused='(prove "Term" ("Eligible") ~> ("A"))', citations=("Select", "Offer", "Pass")),
    "fixtures/modules/control/refused_agenda_unbound": Case(
        "Cut", '(prove "Judgment" ("Proves" ((Free "Ctx") "g") ("P")) ~> ("Yes"))', negative_only=True),
    # A free bag can now be supplied by a child. This theory has no rule
    # that can step from a bag, so the resulting proof question fails.
    "fixtures/modules/gslt/refused_premise_shape": Case(
        "Open", '(prove "T" ("F" ("Zero")) ~> ("Zero"))', negative_only=True),
    # The intermediate node is supplied by the first premise.
    "fixtures/modules/logic/RelationalLogic": Case(
        "PathStep", '(prove "Prop" ("Path" ("A") ("C")) ~> ("Yes"))',
        refused='(prove "Prop" ("Path" ("A") ("X")) ~> ("Yes"))',
        citations=("PathStep", "EdgeAB", "PathBase", "EdgeBC")),
    "fixtures/modules/control/refused_eval_has_step": Case(
        "App", '(prove "Term" ("App" ("Ok") ("Ok")) ~> ("Ok"))', negative_only=True),
    "fixtures/modules/gslt/refused_rewrite_binder_premise": Case(
        "Exchange", '(prove "Proc" ("Start" ("Nu" (x. ("Nu" (y. ("Out" y x)))))) '
        '~> ("Result" ("Nu" (y. ("Nu" (x. ("Out" y x)))))))', negative_only=True),
    "fixtures/indexed_traversal": Case(
        "MapListNil", '(prove ("List" ((Free "Type") "B")) '
        '("MapList" ((Free "Type") "B") ((Free "Type") "B") (z. z) ("lnil" ((Free "Type") "B"))) '
        '~> ("lnil" ((Free "Type") "B")))'),
    "module/LeanLogic": variable(),
    "module/ProofReconstruction": Case(
        "Finish", '(derive (accepts ("finished" ((Free "State") "s"))) (proofs 1) (shared))', extent="pending"),
    "module/OpenTheory": Case("Check", '(derive (check ("NoNames") ("Nothing") '
        '("Single" ("Proven" ("Add" ("Var" ((Free "Name") "p") ("Bool")) ("Nil")) '
        '("Var" ((Free "Name") "p") ("Bool"))))) (shared))', citations=("Variable","Assume")),
    "module/LeanLogicFixtures": Case("LevelZero", '(derive level ("lean:zero") ("lean:zero"))'),
    "module/LeanLogicFormationBlindWitness": Case("LevelOne", '(derive level ("lean:succ" ("lean:zero")) ("lean:succ" ("lean:zero")))'),
    "module/IndexedNatVecAppend": Case("AddSucc", '(prove "Nat" ("Add" ("Succ" ("Zero")) ("Zero")) '
                                       '~> ("Succ" ("Add" ("Zero") ("Zero"))))'),
    "module/IndexedSearchTreeFold": Case("FoldSolved", '(prove "Answer" '
        '("Fold" ("Answer") ("Answer") (x. x) (xs. ("No")) ("solved" ("Answer") ("Yes"))) ~> ("Yes"))'),
    "module/IndexedVectorTreeFold": Case("FoldSolved", '(prove "Answer" '
        '("Fold" ("Answer") (x. x) (n. (xs. (ys. ("No")))) ("solved" ("Yes"))) ~> ("Yes"))'),
}

CASES["fixtures/indexed_folds"] = CASES["module/IndexedSearchTreeFold"]
CASES["fixtures/indexed_append"] = CASES["module/IndexedNatVecAppend"]
CASES["fixtures/modules/gslt/IndexedNatVecAppend"] = CASES["module/IndexedNatVecAppend"]

for source in ("module/IndexedNatVec", "fixtures/modules/gslt/IndexedNatVec"):
    CASES[source] = Case("Zero", '(canonical "Nat" ("Zero"))')


CASES["fixtures/modules/gslt/IndexedArrow"] = Case(
    "Inspect", '(canonical ("Vec" ("Nat") ("Zero")) ("Inspect" ("Nat") (x. ("Zero"))))',
    refused='(canonical ("Vec" ("Nat") ("Zero")) ("Inspect" ("Nat") ("Zero")))')


# Each negative names the failed judgment and the offending declaration.
# A timeout, parser exception or a refusal of an earlier rule is a regression.
FORMATION = "the rewrite needs a source formation for its carrier occurrences"
EQUATION = "an equation needs a scoped formation"
CAPTURE = "a rewrite needs a declared capture at every occurrence"
SCOPE = "undeclared binder dependency"
REFUSALS = {
    "control/refused_sort_mismatch": ("lowering", FORMATION, '"Bad"'),
    "gslt/AllOk": ("lowering", "a rule index is outside its binder", '("BoundOk" (0 0))'),
    "gslt/Chains": ("lowering", "application needs a function type", '("Opaque" ("g" "Term"))'),
    "gslt/refused_collection_equation": (
        "lowering", "ambiguous collection literal", '("Move" (left (LCons "Par" (LCons "Store" LNil))))'),
    "gslt/refused_collection_rewrite": (
        "lowering", "ambiguous collection literal", '("Move" (left (LCons "Par" (LCons "Store" LNil))))'),
    "gslt/refused_declared_binding": (
        "lowering", "both equation patterns repeat binder arguments",
        '("Shadowed" (("P" left (LCons 0 (LCons 0 (LCons 0 (LCons 0 LNil))))) '
        '("P" right (LCons 0 (LCons 0 (LCons 0 (LCons 0 LNil)))))))'),
    "gslt/refused_equation_untyped": ("lowering", EQUATION, '"Loose"'),
    "gslt/refused_exports": ("presentation", "undeclared context sort", '("Open" "x" "Elem")'),
    "gslt/refused_ill_sorted": ("lowering", EQUATION, '"Swap"'),
    "gslt/refused_import": ("reader", "an import of a module file that is not available", '"Missing.module"'),
    "gslt/refused_inductives": (
        "reader", "the telescope repeats a name or shadows a family or constructor", '("Bad" "f")'),
    "gslt/refused_inductive_shadowing": (
        "reader", "the telescope repeats a name or shadows a family or constructor", '("Cons" "Zero")'),
    "gslt/refused_not_instance": ("reader", "an argument that is not an instance of its parameter's theory",
                                  '("NotInstance.Processes" "n" "NotInstance.Names")'),
    "gslt/refused_rest_of_result": ("lowering", CAPTURE, '("Lose" "Lose")'),
    "gslt/refused_rewrite_binder_scope": ("lowering", CAPTURE, '("Exchange" "Exchange")'),
    "gslt/refused_rewrite_binder_sort": ("lowering", "a rewrite binder argument has the wrong sort",
                                        '("Exchange" ("p" right (LCons 0 (LCons 0 (LCons 0 (LCons 0 (LCons 0 LNil)))))))'),
    "gslt/refused_two_instances": ("reader", "a join of declarations that collide",
                                   '(collision (lbl sort "Name") 1 "Name" (lbl sort "Name") 3 "Name")'),
    "gslt/refused_unsorted_variable": ("lowering", EQUATION, '"Bad"'),
}

# Unresolved readings stay visible, separate from the deliberate refusals.
GAPS = {}
