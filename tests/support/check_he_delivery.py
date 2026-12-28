"""Observe written arguments, received values and effects in a fresh space per program."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile

from compare_answers import compare_he

# The default expectation is for repaired HE. Overrides are intentional
# profile differences. An empty answer, an error and an omitted query differ.
CASES = {
    'automatic_declarations': (
        """(: f (-> Number Number))
!(pragma! type-check auto)
!(pragma! type-check off)
(f "text")
!(match &self (f $x) $x)
!(pragma! type-check auto)
(f "bad")
!(println! unreachable)""",
        '[()]\n[()]\n["text"]\n[()]\n[(Error (f "bad") (BadArgType 1 Number String))]',
        {},
    ),
    'automatic_alternatives': (
        """!(pragma! type-check auto)
(: f (-> Number Number))
(: f (-> String Number))
(f 2)
!(match &self (f $x) $x)
(: g (-> Number Number))
!(g "bad")
!(println! unreachable)""",
        '[()]\n[2]\n[(Error (g "bad") (BadArgType 1 Number String))]',
        {},
    ),
    'alpha_result_bags': (
        """!(assertAlphaEqualToResult (superpose ((p $x $x) (q $x))) ((q $z) (p $a $a)))
!(assertAlphaEqualToResultMsg (superpose (a b a)) (b a a) "order")
!(assertAlphaEqualToResultMsg (superpose (a b a)) (b a b) "counts")""",
        '[()]\n[()]\n[(Error (assertAlphaEqualToResultMsg (superpose (a b a)) (b a b)) "counts")]',
        {},
    ),
    'alpha_result_sharing': (
        """!(assertAlphaEqualToResultMsg (superpose ((p $x $x) (p $y $y))) ((p $a $a) (p $b $c)) "sharing")""",
        '[(Error (assertAlphaEqualToResultMsg (superpose ((p $x $x) (p $y $y))) ((p $a $a) (p $b $c))) "sharing")]',
        {},
    ),
    'precheck': (
        """(: n (-> Number))
(= (n) (let $_ (add-atom &self ran) 1))
!(collapse (add-atom (n) a))
!(collapse (match &self ran hit))""",
        '[((Error (add-atom (n) a) (BadArgType 1 SpaceType Number)))]\n[()]',
        {},
    ),
    'once': (
        """(= (bad-space) (let $_ (add-atom &self ran) 1))
!(collapse (add-atom (bad-space) a))
!(collapse (match &self ran hit))""",
        '[((Error 1 (BadType SpaceType Number)))]\n[(hit)]',
        {'he-compat': '[((Error (add-atom 1 a) add-atom expects a space as the first argument))]\n[(hit)]'},
    ),
    'write': (
        """!(bind! &s (new-state 1))
!(collapse (change-state! &s (add-atom &self wrote)))
!(get-state &s)
!(collapse (match &self wrote hit))""",
        '[()]\n[((Error (change-state! (State 1) (add-atom ModuleSpace(GroundingSpace-top) wrote)) (BadArgType 2 Number (->))))]\n[1]\n[()]',
        {},
    ),
    'lookup': (
        """!(bind! &s (new-space))
!(add-atom &s (p 42))
(= (get) (let $_ (add-atom &self ran) &s))
!(collapse (match (get) (p $x) $x))
!(collapse (match &self ran hit))""",
        '[()]\n[()]\n[(42)]\n[(hit)]',
        {},
    ),
    'ops': (
        """(= (word) "s")
(= (f) (< (word) 2))
!(collapse (f))
!(collapse (if (word) yes no))""",
        '[((Error "s" (BadType Number String)))]\n[((Error "s" (BadType Bool String)))]',
        {},
    ),
    'dup': (
        """(= (word) "s")
(: plus (-> Number Number Number))
(= (plus $a $b) (+ $a $b))
!(collapse (plus (word) (superpose (1 2))))""",
        '[((Error "s" (BadType Number String)))]',
        {},
    ),
    'choose': (
        """(= (x) "bad")
(= (x) 3)
!(collapse (+ (x) 1))""",
        '[(4)]',
        {},
    ),
    'ctrl': (
        """!(collapse (metta (chain (unify $y 42 ok no) $_ $y) String &self))
!(collapse (metta (chain (unify $y (+ 1 1) ok no) $_ $y) Number &self))""",
        '[((Error 42 (BadType String Number)))]\n[(2)]',
        {'he-compat': '[(42)]\n[(2)]'},
    ),
    'result': (
        """(: g (-> Number %Undefined%))
(= (g $x) "s")
!(metta (g 1) Number &self)
!(+ 1 (let $v (g 1) $v))""",
        '[(Error "s" (BadType Number String))]',
        {'he-compat': '["s"]\n[(+ 1 "s")]'},
    ),
    'error': (
        """!(chain (unify $h Error ok no) $_ ($h (+ 2 3) why))""",
        '[(Error (+ 2 3) why)]',
        {},
    ),
    'map': (
        """!(map-atom (1 2) $x (eval (unknown $x)))
!(map-atom (1 2) $x (eval (get-type-space &self $x)))""",
        '[(NotReducible NotReducible)]\n[(Number Number)]',
        {},
    ),
    'state': (
        """!(bind! &s (new-state (unknown 1)))
!(get-type &s)
!(get-state &s)""",
        '[()]\n[(StateMonad %Undefined%)]\n[(unknown 1)]',
        {},
    ),
    'numbers': (
        """!(+ 9007199254740992 1)
!(get-type 2/3)
!(get-type 1.0)""",
        '[9007199254740993]\n[%Undefined%]\n[Number]',
        {'extended': '[9007199254740993]\n[Number]\n[Number]'},
    ),
    'templ': (
        """(: a Number)
!(collapse (== (let $v (a a) $v) 1))""",
        '[((Error (a a) (BadType Number (Number Number))))]',
        {'he-compat': '[(False)]'},
    ),
    'late': (
        """(: Nat Type)
(: Tag (-> Bool Type))
(: zero Nat)
(: tagT (Tag True))
(= (F $x) (if (== $x True) Nat Bool))
(: f-first (-> (F $b) (Tag $b) Symbol))
(: f-last (-> (Tag $b) (F $b) Symbol))
(= (f-first $v $t) first)
(= (f-last $t $v) last)
!(collapse (get-type (f-first zero tagT)))
!(collapse (get-type (f-last tagT zero)))
!(collapse (f-first zero tagT))
!(collapse (f-last tagT zero))""",
        '[(Symbol)]\n[(Symbol)]\n[(first)]\n[(last)]',
        {'he-compat': '[()]\n[()]\n[((Error (f-first zero tagT) (BadArgType 1 (F $b) Nat)))]\n[((Error (f-last tagT zero) (BadArgType 2 (F True) Nat)))]'},
    ),
    'index': (
        """(: Held (-> Atom Type))
(: mk (-> (: $n Number) (Held $n)))
(: use2 (-> (Held 2) Symbol))
(= (use2 $x) ok)
!(get-type (mk (+ 1 1)))
!(use2 (mk (+ 1 1)))""",
        '[(Error (mk (+ 1 1)) (BadArgType 1 (: $n Number) Number))]',
        {'he-compat': '[]\n[(Error (mk (+ 1 1)) (BadArgType 1 (: $n Number) Number))]', 'he-dtt': '[(Held 2)]\n[ok]'},
    ),
    'held': (
        """(: Held (-> Atom Type))
(: mk (-> (: $n Atom) (Held $n)))
(: use2 (-> (Held 2) Symbol))
(= (use2 $x) ok)
!(get-type (mk (+ 1 1)))
!(use2 (mk (+ 1 1)))""",
        '[(Error (mk (+ 1 1)) (BadArgType 1 (: $n Atom) Number))]',
        {'he-compat': '[]\n[(Error (mk (+ 1 1)) (BadArgType 1 (: $n Atom) Number))]', 'he-dtt': '[(Held (+ 1 1))]\n[(Error (use2 (mk (+ 1 1))) (BadArgType 1 (Held 2) (Held (+ 1 1))))]'},
    ),
    'range': (
        """!(range-atom "s" 1)
!(range-atom "bad" (add-atom &self ran))
!(collapse (match &self ran hit))""",
        '[(Error (range-atom "s" 1) (BadArgType 1 Number String))]',
        {'he-compat': '[(range-atom "s" 1)]\n[(range-atom "bad" ())]\n[(hit)]', 'he-dtt': '[(range-atom "s" 1)]\n[(range-atom "bad" ())]\n[(hit)]'},
    ),
    'meta': (
        """(: seven (-> $out))
(= (seven) 7)
!(metta (seven) Grounded &self)
!(metta (seven) Symbol &self)""",
        '[7]\n[(Error 7 (BadType Symbol Number))]',
        {},
    ),
    'meta2': (
        """(: gen (-> $out))
(= (gen) (+ 1 1))
!(collapse (metta (gen) Expression &self))
!(collapse (metta (gen) Atom &self))""",
        '[((gen))]\n[((gen))]',
        {},
    ),
    'metavar': (
        """(: e Expression)
(: f (-> $t $t))
(= (f $x) (chain (unify $y 42 ok no) $_ $y))
!(collapse (f e))
(: g (-> $t $t))
(= (g $x) (superpose ((+ 1 1) (foo 1))))
!(collapse (g e))""",
        '[((Error 42 (BadType Expression Number)))]\n[((foo 1))]',
        {},
    ),
    'pair': (
        """(: colour (-> Symbol))
(= (colour) red)
(= (colour) green)
(: pair (-> $t $t %Undefined%))
!(collapse (pair (colour) (colour)))
!(== (cdr-atom (1 2 3)) (cons-atom 2 (3)))""",
        '[((pair red red) (pair red green) (pair green red) (pair green green))]\n[True]',
        {'he-compat': '[((pair red red) (pair red green) (pair green red) (pair green green))]\n[False]'},
    ),
    'alias': (
        """!(chain (unify $x $y ok no) $s1 (chain (unify $y (+ 1 1) ok no) $s2 (metta $x Number &self)))
!(chain (unify $h Error ok no) $_ ($h (+ 2 3) why))""",
        '[2]\n[(Error (+ 2 3) why)]',
        {},
    ),
    'pattern': (
        """(: Fact Type)
(: fact Fact)
(: other Fact)
(: WitnessOf (-> Fact Type))
(: w (WitnessOf fact))
(: check (-> (: $x Fact) (WitnessOf $x) Symbol))
(= (check $a $b) yes)
!(collapse (check fact w))
!(collapse (check other w))""",
        '[((Error (check fact w) (BadArgType 1 (: $x Fact) Fact)))]\n[((Error (check other w) (BadArgType 1 (: $x Fact) Fact)))]',
        {'he-dtt': '[(yes)]\n[((Error (check other w) (BadArgType 2 (WitnessOf other) (WitnessOf fact))))]'},
    ),
    'conditional': (
        """!(collapse (if True 7 (add-atom &self ran)))
!(collapse (match &self ran hit))
!(collapse (if 1 (add-atom &self ran) 0))
!(collapse (match &self ran hit))""",
        '[(7)]\n[()]\n[((Error (if 1 (add-atom ModuleSpace(GroundingSpace-top) ran) 0) (BadArgType 1 Bool Number)))]\n[()]',
        {},
    ),
    'arity': (
        """!(case (bind! &self (add-atom &self ran)) (((Error $call $reason) $reason)))
!(collapse (match &self ran hit))
!(collapse (case (range-atom "bad" (add-atom &self ran)) (((Error $call $reason) $reason))))
!(collapse (match &self ran hit))""",
        '[(BadArgType 1 Symbol SpaceType)]\n[()]\n[((BadArgType 1 Number String))]\n[()]',
        {'he-compat': '[(BadArgType 1 Symbol SpaceType)]\n[()]\n[()]\n[(hit)]', 'he-dtt': '[(BadArgType 1 Symbol SpaceType)]\n[()]\n[()]\n[(hit)]'},
    ),
    'stuck': (
        """(: (foo 1) String)
(= (myid $x) $x)
(= (f) (== (myid (foo (+ 0 1))) 1))
!(collapse (f))""",
        '[((Error (foo 1) (BadType Number String)))]',
        {'he-compat': '[(False)]'},
    ),
    'func': (
        """!(function (+ 1 1))""",
        '[(Error (function (+ 1 1)) NoReturn)]',
        {'he-compat': '[$result]', 'he-dtt': '[(Error (+ 1 1) NoReturn)]'},
    ),
    'pure': (
        """(: zero Nat)
(= (Effect) (let $_ (add-atom &self touched) Nat))
(: effectful (-> (Effect) Symbol))
!(collapse (get-type (effectful zero)))
!(collapse (match &self touched unexpected))""",
        '[()]\n[()]',
        {},
    ),
    'count': (
        """!(get-type 2/3)
!(/ 5 2)
!(% -5 2)
!(+ 9223372036854775807 1)""",
        '[%Undefined%]\n[2]\n[-1]\n[9223372036854775808]',
        {'extended': '[Number]\n[2.5]\n[1]\n[9223372036854775808]'},
    ),
    'func-return': (
        """!(function (return (+ 1 1)))""",
        '[(+ 1 1)]',
        {},
    ),
    'num-div': (
        """!(/ 5 2)
!(% -5 2)
!(get-metatype +)""",
        '[2]\n[-1]\n[Grounded]',
        {'extended': '[2.5]\n[1]\n[Grounded]'},
    ),
    'state-parameters': (
        """(= (eq $x $y) (== $x $y))
!(bind! &n (new-state 1))
!(bind! &s (new-state "a"))
!(collapse (eq &n &s))
!(collapse (eq True 1))""",
        '[()]\n[()]\n[((Error (== (State 1) (State "a")) (BadArgType 2 (StateMonad Number) (StateMonad String))))]\n'
        '[((Error (== True 1) (BadArgType 2 Bool Number)))]',
        {},
    ),
    'numeric-control-and-computed-blame': (
        """(row 1)
(row "one")
(= (count-it $n) (+ 1 (match &self (row $n) 4)))
(= (fetch $n) (+ 1 (match &self (row $n) $n)))
(= (even $n) (== (% $n 2) 0))
!(count-it 1)
!(count-it "one")
!(collapse (fetch 1))
!(collapse (fetch "one"))
!(collapse (even 4))
!(collapse (even "one"))
!(collapse (even (let $_ (add-atom &self touched) 3)))
!(collapse (match &self touched hit))""",
        '[5]\n[5]\n[(2)]\n[((Error "one" (BadType Number String)))]\n[(True)]\n[((Error (% "one" 2) (BadArgType 1 Number String)))]\n[(False)]\n[(hit)]',
        {'he-compat': '[5]\n[5]\n[(2)]\n[((+ 1 "one"))]\n[(True)]\n[((Error (% "one" 2) (BadArgType 1 Number String)))]\n[(False)]\n[(hit)]'},
    ),
}

ROUTES = (
    {},
    {"CETTA_PREPARED_PURE_REFERENCE": "1"},
    {"CETTA_OPEN_EQUATIONS_REFERENCE": "1"},
    {"CETTA_HE_CANONICAL_EXECUTION": "0"},
    {"CETTA_HE_SHARED_EXECUTION": "0"},
    {"CETTA_HE_COMPLETED_DELIVERY": "0"},
    {"CETTA_GC": "1", "CETTA_GC_BUDGET_MB": "1"},
)


def inferred_results():
    """Only accepted results can run the continuation, once per occurrence.

    The type variable stands for Expression here, so every answer of the call
    is checked against it.  Hyperon checks a body that is a value or a grounded
    call, and lets through what superpose, chain or let hands back; he-compat
    checks those answers too.
    """
    prefix = "(: e Expression)\n(: f (-> $t $t))\n"
    writes = """
!(collapse (f e))
!(collapse (let $r (f e) (add-atom &self (got $r))))
!(collapse (match &self (got $v) $v))"""
    bad = lambda n: f"(Error {n} (BadType Expression Number))"
    one = "[((foo 1))]\n[(())]\n[((foo 1))]"
    for name, body, result in [
        ("literal", "42", f"[({bad(42)})]\n[({bad(42)})]\n[()]"),
        ("computed", "(+ 1 1)", f"[({bad(2)})]\n[({bad(2)})]\n[()]"),
        ("expression", "(foo 1)", one),
        ("mixed", "(superpose ((+ 1 1) (foo 1)))", one),
        ("duplicates", "(superpose (42 (foo 1) (foo 1)))",
         "[((foo 1) (foo 1))]\n[(() ())]\n[((foo 1) (foo 1))]"),
        ("rejected", "(superpose (42 43))",
         f"[({bad(42)} {bad(43)})]\n[({bad(42)} {bad(43)})]\n[()]"),
        ("empty", "(empty)", "[()]\n[()]\n[()]"),
    ]:
        source = prefix + f"(= (f $x) {body})" + writes
        yield "inferred-" + name, (source, result, {})
    call = prefix + "(= (f $x) 42)\n"
    for name, consumer in [
        ("nested", "(let $u (f e) (let $r $u (add-atom &self (got $r))))"),
        ("branch", "(let $r (f e) (if True (add-atom &self (got $r)) no))"),
        ("wrapper", "(consume (f e))"),
    ]:
        source = call + "(= (consume $v) (add-atom &self (got $v)))\n"
        source += f"!(collapse {consumer})\n!(collapse (match &self (got $v) $v))"
        yield "inferred-" + name, (source, f"[({bad(42)})]\n[()]", {})
    source = call + """!(bind! &cell (new-state 1))
!(collapse (let $r (f e) (change-state! &cell $r)))
!(get-state &cell)"""
    yield "inferred-state", (source, f"[()]\n[({bad(42)})]\n[1]", {})


def pending_calls():
    """A later tag determines all domains. Width alone consumes no search depth."""
    prefix = """(: Nat Type)
(: z Nat)
(: Tag (-> Bool Type))
(: tagT (Tag True))
(: tagF (Tag False))
(: F (-> Bool Atom Type))
(= (F True $t) Nat)
(= (F False $t) Bool)
"""
    for width in (256, 257):
        for position in (0, width):
            domains = ["(F $b $k)"] * width
            domains.insert(position, "(Tag $b)")
            parameters = " ".join(f"$v{i}" for i in range(width + 1))
            for tag in ("T", "F"):
                args = ["z"] * width
                args.insert(position, "tag" + tag)
                call = "(ask " + " ".join(args) + ")"
                source = prefix + f"""(: ask (-> {" ".join(domains)} Symbol))
(= (ask {parameters}) (let $_ (add-atom &self ran) yes))
!(collapse (get-type {call}))
!(collapse {call})
!(collapse (match &self ran hit))"""
                expected = "[(Symbol)]\n[(yes)]\n[(hit)]"
                if tag == "F":
                    failure = "1 (F $b $k)" if position else "2 (F False $k)"
                    expected = f"[()]\n[((Error {call} (BadArgType {failure} Nat)))]\n[()]"
                yield f"width-{width}-{position}-{tag}", (source, expected, {})


def check_cases(binary, directory, cases, profiles):
    observations = 0
    for case, (source, expected, overrides) in cases:
        program = directory / (case + ".metta")
        program.write_text(source + "\n")
        for profile in profiles:
            args = ["--lang", "he"]
            if profile:
                args.extend(["--profile", profile])
            for route in ROUTES:
                run = subprocess.run([binary, *args, program], text=True, capture_output=True,
                                     timeout=30, env={**os.environ, **route})
                same, difference = compare_he(program, overrides.get(profile, expected), run.stdout)
                if run.returncode or run.stderr or not same:
                    raise AssertionError((case, profile, route, run.returncode, run.stderr, difference))
                observations += 1
    return observations


def check(binary, directory):
    profiles = (None, "he", "he-compat", "extended", "he-dtt")
    observations = check_cases(binary, directory, CASES.items(), profiles)
    observations += check_cases(binary, directory, inferred_results(), profiles)
    observations += check_cases(binary, directory, pending_calls(), ("he-dtt",))
    print(f"PASS: {observations} HE call, state and effect observations")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        check(Path(sys.argv[1]).resolve(), Path(work))
