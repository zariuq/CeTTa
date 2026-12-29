"""Questions whose answers depend on scoped premises, collections or supplied facts."""

from dataclasses import dataclass
from typing import NamedTuple


@dataclass(frozen=True)
class Case:
    label: str
    question: str
    facts: str = ""
    negative: str = ""
    negative_only: bool = False
    citations: tuple[str, ...] = ()
    witness: str = ""
    premise: str = ""
    extent: str = ""
    # Another conclusion for a derivation, or another goal, that the evidence does not prove.
    changed: str = ""
    # Where literal and convertible premises differ, ask both observers.
    equational: tuple["Case", ...] = ()


class Entry(NamedTuple):
    """A named theory of a module, with its questions.

    A question gives all arguments of a judgment unless the inputs list fewer. With (("typed" (0)))
    it gives a term, and the type is part of the answer."""
    theory: str
    cases: tuple[Case, ...]
    inputs: str = "()"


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
                negative=f'(prove "Tm" {source} ~> ("Tm.app" {zero} {numeral}))',
                citations=("M2L-E-NAT", "L2LE-NAT", "READ", "READ-NAT", "LITERAL-Z"))


def vector_lookup():
    first = '("InputRelation" ("Relation" ("QualifiedName" ((Vec "DlIdentifier")))))'
    second = first.replace("InputRelation", "OutputRelation")
    return Case("Later", f'(prove "DlStatement" ("LookupFact" {first} {second}) ~> {second})',
                negative=f'(prove "DlStatement" ("LookupFact" {first}) ~> {second})')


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
                negative=f'(prove "{sort}" ("Pair" {x} {x}) ~> ("Ok"))')


def ground_rule():
    a = '((Free "DlGroundAtomData") "premise")'
    b = '((Free "DlGroundAtomData") "conclusion")'
    ident = '((Free "DlClauseOrdinal") "index") ((Free "DlGrounding") "assignment")'
    body = f'("GroundBody" ((Vec "DlGroundAtomData") {a} {a}))'
    rule = f'("GroundRule" {ident} {b} {body})'
    known = f'("FactStore" ((HashSet "DlGroundAtomData") {a}))'
    result = f'("GroundApplied" ("GroundKey" {ident} {body}) ("FactStore" ((HashSet "DlGroundAtomData") {a} {b})))'
    claim = f'(prove "DlInference" ("ApplyGround" {rule} {known}) ~> {result})'
    return Case("ApplyInstance", claim, negative=claim.replace(known, '("FactStore" ((HashSet "DlGroundAtomData")))'))


def variable():
    bindings = '(binding @0 "Expr") (binding @1 "Expr")'
    assumption = '(given (lookup @1 @0))'
    context = f'(context {bindings} {assumption})'
    proof = (f'(derivation (assumption (sequent 1 (arguments @1 @0) arguments {context}) 3) '
             f'(inference (sequent 0 (arguments @1 @1 @0) arguments {context}) 0 '
             '(fresh 2 0) (parents 1) (reads) (members)))')
    return Case("Var", f'(read-sequent (context {bindings} {assumption}) {proof})',
                negative=f'(read-sequent (context {bindings}) {proof})')


def conversion(label, sort, left, right, *, explicit=False, facts=""):
    goal = f'(prove "{sort}" {left} = {right})'
    witness = f'(witness (forward "{label}" (at) {right}))' if explicit else ""
    return Case(label, goal, facts, witness=witness)


def under_abstraction():
    """A computation below a binder whose type is a parameter of the inference.

    The inner function mentions the outer variable, so eta does not answer the question as well."""
    bool_ = '("Bool")'
    function = f'("Fun" {bool_} {bool_})'
    identity = f'("Abs" {bool_} {bool_} (x. x))'
    applied = f'("Abs" {bool_} {bool_} (x. ("Comb" {bool_} {bool_} ("Abs" {bool_} {bool_} (y. x)) x)))'
    return Case("ABS", f'(derive (equal {function} {applied} {identity}) (proofs 2) (shared))',
                citations=("BETA",), extent="pending")


def derive(claim, options=""):
    return f"(derive ({claim}) {options}(shared))"


def assuming(sorts, given, claim, options="", suggest=""):
    """Ask about names @0, @1, ... of the listed sorts, with judgments assumed of them.

    A page that says what holds in a logic gives no strategy. A term that only the premises of a
    proof mention is suggested to the search, as a function of all the names."""
    context = " ".join([*(f"(binding @{i} {sort})" for i, sort in enumerate(sorts)),
                        *(f"(given ({judgment}))" for judgment in given)])
    if suggest:
        for i in reversed(range(len(sorts))):
            suggest = f"(v{i}. {suggest.replace(f'@{i}', f'v{i}')})"
        options = f"(suggest {suggest}) {options}"
    return f"(derive-sequent (context {context}) ({claim}) {options}(shared))"


def hol_statements():
    bool_, true, false = '("Bool")', '("T")', '("F")'
    function = f'("Fun" {bool_} {bool_})'

    def value(f, x):
        return f'("Comb" {bool_} {bool_} {f} {x})'

    def twice(f, x):
        return value(f, value(f, x))

    def lam(t):
        return f'("Abs" {bool_} {bool_} (p. {t}))'

    def equal(sort, s, t):
        return f'theorem ("Comb" {sort} {bool_} ("Comb" {sort} ("Fun" {sort} {bool_}) ("Equal" {sort}) {s}) {t})'

    def equation(sort, s, t, changed, *citations, names=(), given=(), options="", suggest="", extent=""):
        claim = equal(sort, s, t)
        return Case("MK_EQ", assuming(names, given, claim, options, suggest) if names else derive(claim, options),
                    citations=citations, changed=f"({equal(sort, s, changed)})", extent=extent)

    first, second = equal(bool_, "@0", "@1"), equal(bool_, "@1", "@2")
    return (
        under_abstraction(),
        equation(function, lam("p"), lam("p"), lam(true), "REFL"),
        equation(bool_, value(lam(twice("@0", "p")), "@1"), twice("@0", "@1"), "@1", "BETA", names=(function, bool_)),
        equation(bool_, value("@0", "@2"), value("@1", "@3"), "@3", "DEST_EQ", "MK_COMB",
                 names=(function, function, bool_, bool_),
                 given=(equal(function, "@0", "@1"), equal(bool_, "@2", "@3"))),
        equation(bool_, "@0", "@2", false, "TRANS", names=(bool_,) * 3, given=(first, second), suggest="@1"),
        equation(bool_, "@0", "@1", false, "DEDUCT_ANTISYM_RULE", names=(bool_,) * 2,
                 given=("theorem @0", "theorem @1"), options="(proofs 3) ", extent="pending"),
        equation(bool_, '("Not" @0)', f'("Imp" @0 {false})', f'("Imp" @0 {true})', "NOT_DEF", names=(bool_,)),
        Case("EQ_MP", assuming((bool_,) * 2, (first, "theorem @0"), "theorem @1", suggest="@0"),
             citations=("DEST_EQ",), changed=f"(theorem {false})"),
    )


def megalodon_definition():
    """A constant is its value. The law leaves the type open, and its premise needs the one of the constant."""
    type_ = '("Fun" ("Prop") ("Prop"))'

    def value(p, q):
        return f'("Lam" ("Prop") ("Prop") (x. ("Imp" {p} {q})))'

    false = '("c_False")'
    facts = (f'(constructor "c_False" "Prop") (constructor "c_not" {type_})\n'
             f'(given Stands_not (stands {type_} ("c_not") {value("x", false)}))')
    claim = f'(prove {type_} ("c_not") = '
    return Case("MeansStands", f"{claim}{value('x', false)})", facts, changed=f"{claim}{value(false, 'x')})")


def neutral_heads():
    """A parameter at the head stays neutral and its arguments stay in order."""
    prop = '("Prop")'
    function = f'("Fun" {prop} {prop})'
    call = f'("Ap" {prop} {prop} @0 @1)'
    return (
        Case("HeadItself", assuming((prop, prop), (), f'head {prop} @0 @0', "(proofs 2) "),
             changed=f'(head {prop} @0 @1)', extent="complete"),
        Case("HeadItself", assuming((function, prop), (), f'head {prop} {call} {call}', "(proofs 1) "),
             changed=f'(head {prop} {call} @1)', extent="pending"),
    )


def megalodon_statements():
    """Statements of the logic alone, and statements with its connectives and sets."""
    prop, set_ = '("Prop")', '("Set")'
    operation, predicate = f'("Fun" {prop} {prop})', f'("Fun" {set_} {prop})'

    def every(sort, x, p):
        return f'("All" {sort} ({x}. {p}))'

    def implies(p, q):
        return f'("Imp" {p} {q})'

    def value(sort, f, x):
        return f'("Ap" {sort} {prop} {f} {x})'

    def lam(sort, x, t):
        return f'("Lam" {sort} {prop} ({x}. {t}))'

    def theorem(sort, x, p, changed, *citations, options=""):
        return Case("TermLam", derive(f"theorem {every(sort, x, p)}", options), citations=citations,
                    changed=f"(theorem {every(sort, x, changed)})")

    absurd = every(prop, "p", "p")

    def converted(sorts, written, other):
        """A proposition follows from another one that computes to the same."""
        return Case("Conversion", assuming(sorts, (f"theorem {written}",), f"theorem {other}", "(proofs 2) ", written),
                    changed=f"(theorem {absurd})", extent="pending")

    def twice(x):
        return value(prop, "@0", value(prop, "@0", x))

    applied = value(prop, lam(prop, "q", "q"), "p")
    holds = every(set_, "y", value(set_, "f", "y"))
    # Two sets are equal if each relation that holds of them holds with the two exchanged.
    related = value(set_, f'("Ap" {set_} {predicate} r x)', "x")
    reflexive = every(f'("Fun" {set_} {predicate})', "r", implies(related, related))
    return (
        theorem(prop, "p", implies("p", "p"), "p", "ProofLam"),
        theorem(prop, "p", implies("p", applied), applied, "ProofLam", "Conversion"),
        theorem(predicate, "f", implies(holds, holds), holds, "ProofLam"),
        Case("ProofApp", assuming((prop, prop), (f'theorem {implies("@0", "@1")}', "theorem @0"), "theorem @1",
                                  suggest="@0"), changed=f"(theorem {absurd})"),
        converted((operation, prop), value(prop, lam(prop, "q", twice("q")), "@1"), twice("@1")),
        # The argument of a predicate on predicates, written with and without its variable.
        converted((f'("Fun" {predicate} {prop})', predicate),
                  value(predicate, "@0", lam(set_, "x", value(set_, "@1", "x"))), value(predicate, "@0", "@1")),
    ), (
        theorem(set_, "x", f'("Eq" {set_} x x)', f'("Eq" {set_} x ("Empty_set"))', "ProofLam", "Conversion",
                options=f"(suggest (x. {reflexive})) "),
        theorem(set_, "N", '("In" N ("UnivOf" N))', '("In" ("UnivOf" N) N)', "UnivOf_In"),
    )


def peano_statements():
    zero, true = '("zero")', '("tru")'

    def theorem(label, p, changed, *citations, options=""):
        return Case(label, derive(f'theorem ("Wff") {p}', options), citations=citations,
                    changed=f'(theorem ("Wff") {changed})')

    def every(p):
        return f'("al" (x. {p}))'

    def equal(a, b):
        return f'("eq" {a} {b})'

    def negation(p):
        return f'("not" {p})'

    total, successor = f'("add" x {zero})', '("suc" x)'
    different = f'("ne" {successor} {zero})'
    return (
        theorem("ax_gen", every(equal(total, "x")), every(equal(total, zero)), "add0"),
        theorem("ax_mp", f'("im" ("ex" (x. {equal("x", zero)})) {true})', f'("im" {true} {negation(true)})',
                "itru", "ax_1"),
        # a != b is defined to be ~ a = b.
        theorem("Conversion", every(negation(equal(successor, zero))), every(negation(equal("x", zero))),
                "peano1", "ax_gen", options=f"(suggest {every(different)}) "),
    )


def dedukti_statements():
    """Types that are given with their terms, and types that a term determines in simple type theory."""
    type_ = '("Sort" ("Type"))'

    def pi(domain, x, codomain):
        return f'("Pi" {domain} ({x}. {codomain}))'

    def app(f, *arguments):
        for argument in arguments:
            f = f'("App" {f} {argument})'
        return f

    def typed(label, sorts, term, type_of, changed, *citations, options="", suggest=""):
        claim = f"typed {term} {type_of}"
        given = [f"typed @{i} {sort}" for i, sort in enumerate(sorts)]
        names = ('"Expr"',) * len(sorts)
        return Case(label, assuming(names, given, claim, options, suggest) if names else derive(claim, options),
                    citations=citations, changed=f"(typed {term} {changed})", extent="pending" if options else "")

    def converted(*sorts):
        """The type of the last name computes to the first name."""
        return typed("Conversion", sorts, f"@{len(sorts) - 1}", "@0", type_, options="(proofs 3) ", suggest=sorts[-1])

    prop, set_ = '("Prop")', '("Set")'

    def proof(p):
        return app('("Prf")', p)

    return (
        typed("Abstraction", (type_,), '("Lam" @0 (x. x))', pi("@0", "x", "@0"), pi("@0", "x", type_)),
        typed("Product", (type_,), pi("@0", "x", type_), '("Sort" ("Kind"))', type_, "Universe"),
        converted(type_, app(f'("Lam" {type_} (x. x))', "@0")),
        converted(type_, "@0", app('("Lam" @0 (x. @0))', "@1")),
    ), (
        typed("Application", (), app('("arr")', '("i")', '("o")'), set_, prop, "arr_type", "i_type", "o_type",
              options="(proofs 3) "),
        typed("Product", (), pi(prop, "p", proof("p")), type_, prop, "Prop_type", "Prf_type", "Application",
              options="(proofs 3) "),
        # From f : (x:a) -> b x and y : a follows f y : b y.
        typed("Application", (type_, pi("@0", "x", type_), "@0", pi("@0", "x", app("@1", "x"))),
              app("@3", "@2"), app("@1", "@2"), "@0", options="(proofs 2) "),
        # A proof of p => q, applied to a proof of p, is a proof of q.
        typed("Application", (prop, prop, proof(app('("imp")', "@0", "@1")), proof("@0")),
              app("@2", "@3"), proof("@1"), proof("@0"), "Conversion", "Product",
              options="(proofs 5) ", suggest=pi(proof("@0"), "x", proof("@1"))),
    )


def lean_statements():
    """Equality of proofs and functions, and what a function and a local definition compute."""
    prop, type_ = '("lean:sort" ("lean:zero"))', '("lean:sort" ("lean:succ" ("lean:zero")))'

    def equal(label, types, left, right, type_of, changed):
        given = [f"lookup @{i} {sort}" for i, sort in enumerate(types)]
        return Case(label, assuming(('"Expr"',) * len(types), given, f"eq {left} {right} {type_of}", "(proofs 3) "),
                    citations=("Var",), changed=f"(eq {left} {changed} {type_of})", extent="pending")

    def computed(label, written):
        """The value @1 goes into a body, and a body that does not use it stays as it is."""
        return [equal(label, (type_, "@0", "@0"), written.replace("BODY", body), answer, "@0", other)
                for body, answer, other in (("x", "@1", "@2"), ("@2", "@2", "@1"))]

    arrow, identity = '("lean:pi" @0 (x. @0))', '("lean:lam" @0 (x. x))'
    return (
        variable(),
        equal("ProofIrrel", (prop, "@0", "@0"), "@1", "@2", "@0", "@0"),
        equal("Eta", (type_, arrow), '("lean:lam" @0 (x. ("lean:app" @1 x)))', "@1", arrow, identity),
    ), (
        *computed("Beta", '("lean:app" ("lean:lam" @0 (x. BODY)) @1)'),
        *computed("Zeta", '("lean:let" @1 @0 (x. BODY))'),
    )


def dedukti_installation():
    """Only a checked, definable head can install the directed equation."""
    a, b = ('((Free "Expr") "' + n + '")' for n in ("a", "b"))
    facts = (f'(given A (declared {a} ("Sort" ("Type"))))\n'
             f'(given B (declared {b} ("Sort" ("Type"))))\n'
             f'(given Def (definable {a}))')

    goal = f'(prove "Declaration" ("Submit" ("Arrow" {a} {b})) ~> ("~>" {a} {b}))'
    return Case("Install", goal, facts=facts,
                changed=f'(prove "Declaration" ("Submit" ("Arrow" {a} {b})) ~> ("~>" {b} {a}))')


def dedukti_clauses():
    """The answers of the checker, one for each form of term.

    An answer names operations on typings, which belong to the program that checks."""
    f, a, sort = (f'((Free "Expr") "{name}")' for name in ("f", "a", "A"))
    position, constant = '((Free "Index") "x")', '((Free "Name") "c")'
    type_, kind = '("Sort" ("Type"))', '("Sort" ("Kind"))'

    def types(term):
        return f'("derive" {term})'

    def clause(label, term, answer, changed):
        goal = f'(prove "Typing" {types(term)} ~> '
        return Case(label, f"{goal}{answer})", changed=f"{goal}{changed})")

    def compare(typing, expected, then):
        return f'("Check" {typing} {expected} {then})'

    def equal(type_of):
        return f'("Equal" {type_of})'

    def product(function, argument):
        instance = equal(f'("Instantiate" B {a})')
        return f'("AsPi" {types(function)} (A. (B. {compare(types(argument), "A", instance)})))'

    def under(typing):
        function = equal(f'("Pi" {sort} (x. ("Instantiate" B x)))')
        return compare(types(sort), type_, f'("Under" {sort} (x. {typing}) (B. {function}))')

    body = types(f'("App" {f} ("Local" x))')

    def universe(expected):
        found = equal('("Sort" s)')
        return compare(types(sort), expected, f'("UnderUniverse" {sort} (x. {body}) (s. {found}))')

    applied = f'(x. ("App" {f} x))'
    return (
        clause("Variable", f'("Local" {position})', equal(f'("LocalType" {position})'), equal(f'("Local" {position})')),
        clause("Declared", f'("Constant" {constant})', equal(f'("ConstantType" {constant})'),
               equal(f'("Constant" {constant})')),
        clause("TypeInKind", type_, equal(kind), equal(type_)),
        clause("Apply", f'("App" {f} {a})', product(f, a), product(a, f)),
        clause("Abstract", f'("Lam" {sort} {applied})', under(f'("Typed" {body})'), under(body)),
        clause("Quantify", f'("Pi" {sort} {applied})', universe(type_), universe(kind)),
    )


def exchange(label, *, guarded=False):
    left = '("Par" ("Nu" (x. ("Nu" (y. ("Out" y x))))) ("Nil"))'
    right = left.replace('"Out" y x', '"Out" x y')
    facts = '(relation-table "allowed" (sorts "Proc") (tuple ("Nil")))' if guarded else ""
    return conversion(label, "Proc", left, right, facts=facts)


# The default entries of these two raw syntax examples are deliberately
# checked as negative inputs to the sorted reader as well.
TYPED_ENTRIES = {
    "module/MegalodonLogic.module": Entry("SetTheory", megalodon_statements()[1]),
    "module/DeduktiLogic.module": Entry("SimpleTypeTheory", dedukti_statements()[1], '(("typed" (0)))'),
    "module/LeanLogic.module": Entry("Extended", lean_statements()[1], '(("eq" (0 1)) ("lookup" (0)))'),
    "module/MM0Logic.module": Entry("PeanoArithmetic", (
        conversion("an_def", "Wff", '("an" ("tru") ("tru"))', '("not" ("im" ("tru") ("not" ("tru"))))', explicit=True),
        Case("ax_1", '(derive (theorem ("Wff") ("im" ("tru") ("im" ("tru") ("tru")))) (shared))'),
        *peano_statements())),
    "fixtures/modules/gslt/AllOk.module": Entry("Scoped", (
        Case("AllUnder", '(prove "Term" ("All" (a. ("Items" a ("Zero")))) ~> ("Ok"))',
             premise='(scope (sorts "Term") (x. (step "Term" x ("Ok"))))',
             negative='(prove "Term" ("All" (a. ("Items" a ("Succ" ("Zero"))))) ~> ("Ok"))'),
        Case("AllOk", '(prove "Term" ("Check" ("Items" ("Zero") ("Zero"))) ~> ("Ok"))',
             negative='(prove "Term" ("Check" ("Items" ("Zero") ("Succ" ("Zero")))) ~> ("Ok"))'),
        Case("AllOk", '(prove "Term" ("Check" ("Items")) ~> ("Ok"))'))),
    "fixtures/modules/gslt/Chains.module": Entry("Application", (
        Case("Beta2", '(prove "Term" ("App2" ("Lam2" (x. (y. ("Pair" x y)))) ("A") ("B")) ~> ("Pair" ("A") ("B")))',
             negative='(prove "Term" ("App2" ("Lam2" (x. (y. ("Pair" x y)))) ("A") ("B")) ~> ("Pair" ("B") ("A")))'),
        Case("ObjectApp", '(prove "Term" ("Invoke" ("A") ("B")) ~> ("App" ("A") ("B")))',
             negative='(prove "Term" ("Invoke" ("A") ("B")) ~> ("App" ("B") ("A")))'))),
}


CASES = {
    # These rules need a provider or a dependent sort to have a closed observation.
    "fixtures/modules/ordered/Conversion": Case(
        "Parent", '(prove "T" ("B") ~> ("A"))',
        '(relation-table "known" (sorts "T") (tuple ("A")))',
        '(prove "T" ("B") ~> ((Free "T") "other"))', citations=("Use",),
        witness='(witness (rewrite "Parent" (at) ("A") (premises (step "T" ("A") ("B") '
                '(witness (rewrite "Use" (at) ("B") (premises (fact "known" (sorts "T") '
                '(tuple ("A"))))))))))',
        equational=(Case("Use", '(prove "T" ("B") ~> ("A"))',
                         '(relation-table "known" (sorts "T") (tuple ("A")))',
                         citations=("Alias", "Use", "Alias")),)),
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
        negative='(canonical (Pi "Nat" (n. ("TagValue" n))) (i. ("Tag" ("Zero"))))'),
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
    "module/definitions/PeTTaText": (
        Case("kindOf.str:concat", '(prove "Kind" ("kindOf" ("str:concat"))'
             ' ~> ("primitive" ("held-none") ("binary" ("str:concat"))))',
             changed='(prove "Kind" ("kindOf" ("str:concat")) ~> ("ordinary"))'),
        Case("divide.by-zero", '(prove "Found" ("compute" ("/") ((Free "Integer") "x") ("0")) ~> ("nothing"))'),
    ),
    "module/ApplicationSpines": Case(
        "Peel",
        '(prove ("Pair" ("Expr") ("Exprs")) ("Spine" ("Apply" ("Universe") ("Variable")) ("Empty"))'
        ' ~> ("PairOf" ("Expr") ("Exprs") ("Universe") ("Cons" ("Variable") ("Empty"))))',
        negative='(prove ("Pair" ("Expr") ("Exprs")) ("Spine" ("Universe") ("Empty"))'
                ' ~> ("PairOf" ("Exprs") ("Expr") ("Empty") ("Universe")))',
        citations=("AtUniverse",)),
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
        negative='(prove "Term" ("Box" (x. ("Touch" x))) ~> ("Keep" (x. ("Touch" x))))'),
    "module/gold/SouffleDatalog/Core": ground_rule(),
    "module/gold/SouffleDatalog/GroundKernel": ground_rule(),
    "module/gold/SouffleDatalog/ScalarRealization": ground_rule(),
    "fixtures/carrier_growth": Case(
        "Select", '(prove "Proc" ("Par" ("Ready") ("Choice" ((HashBag "Guard") ("Mark") ("Quiet"))) ("Ready")) '
        '~> ("Record" ((HashBag "Proc") ("Ready")) ((HashBag "Guard") ("Quiet"))))'),
    "fixtures/freshness_premises": Case(
        "Apart", '(prove "Term" ("Pair" ((Free "Name") "x") ("Var" ((Free "Name") "y"))) ~> ("Ok"))',
        negative='(prove "Term" ("Pair" ((Free "Name") "x") ("Var" ((Free "Name") "x"))) ~> ("Ok"))'),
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
        negative='(prove "Proc" ("Start" ("Nu" (x. ("Nu" (y. ("Packed" y x)))))) '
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
        negative='(prove "Item" ("Map" ("Item") ("Red") (a. ("Id" ("Item") ("Red")))) ~> ("Red"))'),
    "fixtures/scoped_equations": Case(
        "Agree", '(prove "T" ("Same" ("Bind" (x. x)) ("Bind" (y. y))) ~> ("Bind" (w. w)))',
        negative='(prove "T" ("Same" ("Bind" (x. x)) ("Bind" (y. ("A")))) ~> ("Bind" (w. w)))'),
    "fixtures/scoped_guards": Case(
        "Mixed", '(prove "T" ("Mix" (x. (y. ("Pair" x y)))) ~> ("Send" (u. (v. ("Pair" v u)))))',
        '(relation-table "both" (sorts "T") (tuple ("Pair" ("Nu" (u. ("Pair" u u))) ("Send" (v. (w. ("Pair" v w)))))))',
        '(prove "T" ("Mix" (x. (y. ("Pair" x ("A"))))) ~> ("Send" (u. (v. ("Pair" v u)))))'),
    "fixtures/spine_calls": Case(
        "Later", '(prove "T" ("Keep" (x. (y. y))) ~> ("A"))',
        negative='(prove "T" ("Keep" (x. (y. x))) ~> ("A"))', citations=("Later", "Return", "Agree")),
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
    "fixtures/absent_judgments": Case("Default", '(derive (kindOf ("C") ("Other")))', changed='(kindOf ("C") ("One"))'),
    "fixtures/absent_judgments_in_words": Case("Free", '(derive (free ("App" ("Nat") ("App" ("Nat") ("Nat")))))',
        changed='(free ("App" ("Nat") ("Nat")))'),
    "fixtures/purse_layers_in_words": Case(
        "Comm", '(prove "Account" ("Paid" ("Par" ("Input" ((Free "Name") "a") (x. ("Drop" x))) '
        '("Output" ((Free "Name") "a") ("Zero"))) ("Coin" ("For" ((Free "Name") "a") ("None")))) '
        '~> ("Paid" ("Drop" ("Quote" ("Zero"))) ("For" ((Free "Name") "a") ("None"))))',
        changed='(prove "Account" ("Paid" ("Par" ("Input" ((Free "Name") "a") (x. ("Drop" x))) '
        '("Output" ((Free "Name") "a") ("Zero"))) ("Coin" ("For" ((Free "Name") "a") ("None")))) '
        '~> ("Paid" ("Drop" ("Quote" ("Zero"))) ("Coin" ("For" ((Free "Name") "a") ("None")))))'),
    "fixtures/judgment_apartness": Case("TwoNames", "(derive scoped)"),
    "fixtures/judgment_telescopes": Case("Scoped", "(derive scoped)"),
    "fixtures/freshness_scopes": Case(
        "DropFree", '(prove "Term" ("Free" ((Free "Name") "a") ("Var" ((Free "Name") "b"))) '
        '~> ("Lam" (x. ("Var" ((Free "Name") "b")))))',
        negative='(prove "Term" ("Free" ((Free "Name") "a") ("Var" ((Free "Name") "a"))) '
        '~> ("Lam" (x. ("Var" ((Free "Name") "a")))))'),
    "fixtures/application_roles": Case(
        "Explicit", '(prove "Term" ("Body" ("Lam" (u. ("Var" u))) ("B")) ~> ("Var" ("B")))',
        negative='(prove "Term" ("Body" ("Lam" (u. ("Var" u))) ("B")) ~> ("Var" ("A")))'),
    "fixtures/modules/gslt/ScopedCollectionJudgments": Case(
        "First", '(derive (early ("Par" ("A"))))'),
    "fixtures/modules/gslt/TypedCollectionArguments": Case(
        "Ask", '(derive (prove (sorts "D" "P") ("DoneD") ~> ("DoneP")))'),
    "fixtures/modules/gslt/ScopedCollections": Case(
        "Comm", '(prove "P" ("Par" ("A") ("B")) ~> ("Par" ("C")))',
        negative='(prove "P" ("Save" ("A") ("B")) ~> ("Save" ("C")))'),
    "fixtures/calculator/fixtures/cond_built_bag_judgment": Case(
        "RBagRev", '(derive (prove "Ans" ("ChkBagRev" ("A")) ~> ("Done")))',
        negative='(prove "Ans" ("ChkBagRev" ("B")) ~> ("Done"))'),
    "fixtures/collection_conditions": Case(
        "Reversed", '(derive (prove "T" ("Flip" ("A")) ~> ("Done")))'),
    "fixtures/conditional_conversion": Case(
        "Finish", '(derive (prove "T" ("Cold") ~> ("Done")))'),
    "fixtures/guarded_transport": Case("Nested", "(derive nested)"),
    "fixtures/judgment_search": Case("First", '(derive (path ("Start") ("Right")) (shared))'),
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
        "next-any", '(prove "Node" ("n:next" ("n:a")) ~> ("n:next" ((Free "Node") "z")))',
        negative='(prove "Node" ("n:a") ~> ((Free "Node") "w"))'),
    "fixtures/internal_conversion": Case(
        "Plain", '(prove "Term" ("Literal") ~> ("Done"))',
        negative='(prove "Term" ("Ask") ~> ("Done"))', citations=("Plain", "Fire"),
        equational=(Case("Plain", '(prove "Term" ("Literal") ~> ("Done"))', citations=("Plain", "Fire")),
                    Case("Input", '(prove "Term" ("Ask") ~> ("Done"))', citations=("Input", "Alias", "Fire")))),
    "fixtures/reply_matching": Case(
        "Select", '(prove "Term" ("Eligible") ~> ("B"))',
        negative='(prove "Term" ("Eligible") ~> ("A"))', citations=("Select", "Offer", "Pass")),
    "fixtures/modules/control/refused_agenda_unbound": Case(
        "Cut", '(prove "Judgment" ("Proves" ((Free "Ctx") "g") ("P")) ~> ("Yes"))', negative_only=True),
    # A free bag can now be supplied by a child. This theory has no rule
    # that can step from a bag, so the resulting proof question fails.
    "fixtures/modules/gslt/refused_premise_shape": Case(
        "Open", '(prove "T" ("F" ("Zero")) ~> ("Zero"))', negative_only=True),
    # The intermediate node is supplied by the first premise.
    "fixtures/modules/logic/RelationalLogic": Case(
        "PathStep", '(prove "Prop" ("Path" ("A") ("C")) ~> ("Yes"))',
        negative='(prove "Prop" ("Path" ("A") ("X")) ~> ("Yes"))',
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
    "module/LeanLogic": lean_statements()[0],
    "module/HOLLogic": hol_statements(),
    "module/MegalodonLogic": megalodon_statements()[0],
    "module/MegalodonComputation": (megalodon_definition(), *neutral_heads()),
    "module/MegalodonMeanings": megalodon_definition(),
    "module/DeduktiLogic": dedukti_statements()[0],
    "module/DeduktiProofs": dedukti_clauses(),
    "module/DeduktiInstallation": dedukti_installation(),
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
    negative='(canonical ("Vec" ("Nat") ("Zero")) ("Inspect" ("Nat") ("Zero")))')


# Each negative names the failed judgment and the offending declaration.
# A timeout, parser exception or a diagnosis at an earlier rule is a regression.
FORMATION = "the sorts in this rewrite do not fit, or a name in it has none"
EQUATION = "the sorts in this equation do not fit, or a name in it has none"
CAPTURE = "a rewrite needs a declared capture at every occurrence"
SCOPE = "undeclared binder dependency"
INVALID_CASES = {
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
