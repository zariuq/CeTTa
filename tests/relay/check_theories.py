"""Exercise authored theories through Relay and the scoped Transform reader."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from relay_theories import compile_sources, compile_views

IMPORT = "!(import! &self theory)\n"
QUESTIONS = (ROOT / "tests/relay/theory_cases.metta").read_text()
CORE = 35
COUNTS = {"Shared": 12, "Common": 16, "Foundation": 17, "Aczel": 19,
          "Compact": 18, "HOTG": 25, "Dependent": CORE + 6 + 10, "CubicalPaths": CORE + 12,
          "SimpleFunctions": 8, "ExplicitPaths": 6, "ScopedEquations": 10,
          "RequestReplay": 6, "Sealed": 4, "DependentProofs": 10, "ExplicitPathsProofs": 10}


def run(binary, program):
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "theory.metta"
        source.write_text(program)
        result = subprocess.run([binary, "--lang", "relay", "--quiet", source],
                                cwd=ROOT, text=True, capture_output=True, timeout=120)
    if result.returncode or result.stderr:
        raise AssertionError((result.returncode, result.stderr[:500]))
    return result.stdout.splitlines()


def check(binary, program, *expected):
    rows = run(binary, program)
    if rows != [f"[{e}]" for e in expected]:
        raise AssertionError((rows[:20], expected))
    return len(rows)


def batch(profile):
    return QUESTIONS + f"""
!(let* (($name {profile}) ($rows (across $name)))
    (Profile $name (size-atom $rows)
       (foldl-atom $rows True $ok $q
          (and $ok (== (theory:check $name $q 60000) (Checked $name))))))
"""


def examples(binary):
    notebook = (ROOT / "examples/relay/theories.metta").read_text()
    n = check(binary, notebook,
              "(Checked Foundation)", "(Rejected article)", "(Rejected article)",
              "(Checked Foundation)", "(NotDerived Common)",
              "(Checked Aczel)", "(NotDerived Foundation)", "(Checked Compact)",
              "(NotDerived Compact)", "(Checked HOTG)", "(Checked Dependent)",
              "(NotDerived Dependent)",
              '"Dependent ⊢ (fun x : Nat => (Refl x)) : (Π (x : Nat), (Id Nat x x))"',
              '"HOTG ⊢ (∀ x, (x ∈ (UnivOf x)))"',
              '"HOTG ⊢ (∀ x, ((Power x) ∈ (UnivOf x)))"')
    n += check(binary, IMPORT + """
!(map-atom (theory:names) $n
   (== (scope:generalize (theory:records (theory:modes $n)))
       (scope:generalize (filter-atom (theory:forms $n) $r (== (car-atom $r) ports)))))
""", "(" + " ".join(["True"] * len(COUNTS)) + ")")
    n += check(binary, (ROOT / "examples/relay/checked_count.metta").read_text(),
               "(succ (succ zero))", "(succ zero)", "(Proof (Checked Dependent) (Rejected article))",
               "(NotDerived Dependent)", "(Rejected type-mismatch)", "(NotDerived Dependent)",
               "(Checked Dependent)", "(Pending search)")
    n += check(binary, (ROOT / "examples/relay/compact_questions.metta").read_text(),
               "(Checked Compact)", "(NotDerived Compact)", "(NotDerived Compact)",
               "(Checked Compact)", "(NotDerived Compact)", "(Checked Compact)",
               "(Open 1)", "(Excluded 2)", "False", "(Open 3)", "True",
               "(Page ((Open 0) (Open 1)) more)", "(Page ((Excluded 2)) complete)",
               "(Page ((Open 0) (Open 1) (Open 2) (Open 3)) more)")
    return n


def nested_sets(binary):
    n = check(binary, (ROOT / "examples/relay/nested_sets.metta").read_text(),
              "False", "True", "False", "True", "True", "True", "False",
              "True", "False", "False", "True", "(Checked Compact True)",
              "(Rejected article)", "(Rejected decision)", "(Pending budget)",
              "(NotDerived Compact)")
    cases = (ROOT / "tests/relay/compact_cases.metta").read_text()
    expected = [
        # Singleton of U, both orders of inclusion.
        True, True, False, False, True, True, False, True,
        # D and its subcollection of sets containing U.
        False, True, True, True, False, True, True,
        # Incompatible and disjunctive equalities, finite and nested forms.
        True, True, True, True, True, True, False, True, True, True,
        # U and D both contain U. D does not contain {U}.
        True, False, True, False,
        # Only the last of the two empty-based requirements adds ∅ back.
        True, False, False, True,
    ]
    check(binary, cases + """
!(map-atom (compact:cases) $q (compact:ask $q 5000))
""", "(" + " ".join(map(str, expected)) + ")")
    n += len(expected)
    n += check(binary, cases + """
!(bind! &q (quote (Equal EmptySet (Collect (fn p (Same p p))))))
!(bind! &r (compact:explain &q 5000))
!(compact:review &q &r 5000)
!(compact:review (Subset EmptySet (quote (Collect (fn p (Same p p))))) &r 5000)
!(compact:review &q (Comparison Equal False (derivation)) 5000)
!(compact:ask (Equal EmptySet $open) 5000)
!(compact:ask (Equal EmptySet (quote (Collect (fn x (Same x (Collect (fn y (Same x y)))))))) 5000)
!(compact:ask (Equal EmptySet (quote (Collect (fn p (Same p (Collect (fn q (Same q q)))))))) 1)
!(compact:ask (Other EmptySet EmptySet) 5000)
!(compact:ask (Member EmptySet) 5000)
""", "(Checked Compact False)", "(Rejected decision)", "(Outside article)",
               "(Outside open)", "(NotDerived Compact)", "(Pending search)",
               "(Outside operation)", "(Outside question)")
    n += check(binary, (ROOT / "examples/relay/compact_witnesses.metta").read_text() + """
!(compact:check-separation &c &s (Fresh True (-1)) 5000)
!(compact:check-separation &c &s (Fresh True (a)) 5000)
!(compact:check-separation &c &s (Fresh True 1) 5000)
!(compact:check-separation &s EmptySet (Named 0) 5000)
!(compact:check-separation &s &d (Named 0) 5000)
!(compact:check-separation &s &d Included 5000)
!(compact:check-separation &u &s Included 5000)
!(compact:check-separation &s EmptySet (Named -1) 5000)
!(compact:check-separation &s EmptySet (Named 1.0) 5000)
!(compact:check-separation &s EmptySet (Named True) 5000)
!(compact:check-separation &s EmptySet (quote (Named $i)) 5000)
!(compact:check-separation &c &s (Fresh True (0 0)) 5000)
!(compact:check-separation &c &s (Fresh True (0)) 0)
""", "(Named 1)", "Included", "(Fresh False ())", "(Fresh True ())", "(Fresh True (0))",
               "(Checked Compact (Fresh True (0)))", *["(Rejected witness)"] * 6,
               "(Checked Compact (Named 0))", "(Rejected witness)", "(Checked Compact Included)",
               *["(Rejected witness)"] * 4, "(Outside open)", "(Checked Compact (Fresh True (0 0)))",
               "(Pending budget)")
    return n


def positive_implications(binary):
    # One bit each for the diagonal, empty set, universal set and
    # self-membership class. The last two columns have two spellings;
    # treating the spellings as independent bits gives wrong answers.
    import random
    rng = random.Random(901)
    universe = "(Collect (fn y (Same y y)))"
    diagonal = "(Collect (fn z (In z z)))"
    params = [("EmptySet", 1), (universe, 2), (f"(Union (PairSet {universe} EmptySet))", 2),
              (diagonal, 3), (f"(Collect (fn t (In t {diagonal})))", 3)]
    def truth(bit):
        return sum(1 << x for x in range(16) if x & (1 << bit))

    def leaf(i):
        if i < 0:
            return "(In x x)", truth(0)
        name, bit = params[i]
        return f"(In {name} x)", truth(bit)

    def form(depth):
        if not depth or rng.randrange(3) == 0:
            return leaf(rng.randrange(-1, len(params)))
        a, x = form(depth - 1)
        b, y = form(depth - 1)
        if rng.randrange(2):
            return f"(Both {a} {b})", x & y
        return f"(Either {a} {b})", x | y

    rows = [(leaf(i), leaf(j)) for i in range(-1, 5) for j in range(-1, 5)]
    rows += [(form(3), form(3)) for _ in range(24)]
    n = 0
    for start in range(0, len(rows), 10):
        script, expected = ["!(import! &self compact)"], []
        for (a, x), (b, y) in rows[start:start+10]:
            script.append(f"""!(let* (($x (quote (Collect (fn x {a}))))
                          ($y (quote (Collect (fn x {b}))))
                          ($w (compact:separate $x $y 5000)))
                        (case (compact:check-separation $x $y $w 5000)
                          (((Checked Compact $answer) (== $answer Included))
                           ($other $other))))""")
            expected.append(str(x & ~y == 0))
        n += check(binary, "\n".join(script), *expected)
    return n


def controls(binary):
    n = check(binary, IMPORT + """
!(theory:check Dependent (quote (has (Sort 0) (Sort 0))) 1000)
!(theory:check Dependent (quote (has (fn x Nat (quote x)) (Pi y Nat (Code Nat)))) 1000)
!(theory:check Dependent (quote (computes (J Nat zero (fn y (fn p (Id (Id Nat zero y) y y))) (Refl (Refl zero)) zero (Refl zero)) (Refl (Refl zero)) (Id (Id Nat zero zero) (Refl zero) (Refl zero)))) 5000)
!(theory:check Compact (quote (positive (TestAt (fn x (Implies (In x x) Falsehood))))) 1000)
!(theory:check Compact (quote (positive (TestAt (fn x (Same x (PairSet x x)))))) 1000)
!(theory:check Common (quote (bounded (All (fn x (Implies (In x x) (Same x x)))))) 1000)
!(theory:check Common (quote (bounded (All (fn x (Implies (In x EmptySet) (Same x x)))))) 1000)
!(theory:check Common (quote (proves (Restrict (fn x (Some (fn y (Same x y)))) Initial (Witness EmptySet (fn y (Same EmptySet y)) (Reflexive EmptySet))) (In EmptySet (Separate Infinity (fn x (Some (fn y (Same x y)))))))) 1500)
""", *["(NotDerived Dependent)"] * 3, *["(NotDerived Compact)"] * 2,
              "(NotDerived Common)", "(Checked Common)", "(NotDerived Common)")
    # A raw contraction cannot certify an ill-typed source. A valid
    # reduction inside the path cannot certify two steps as one.
    n += check(binary, IMPORT + """
!(theory:check Dependent (quote (computes (J Nat zero (fn y (fn p Nat)) zero (succ zero) (Refl zero)) zero Nat)) 60000)
!(theory:check Dependent (quote (computes (J Nat zero (fn y (fn p Nat)) zero zero (Refl (succ zero))) zero Nat)) 60000)
!(theory:check Dependent (quote (computes (Ann Nat True) True Nat)) 60000)
!(theory:check Dependent (quote (computes (J Nat zero (fn y (fn p Nat)) zero zero (Ann (Id Nat zero zero) (Refl zero))) zero Nat)) 60000)
""", *["(NotDerived Dependent)"] * 4)
    n += check(binary, IMPORT + """
!(theory:derive Dependent (quote (has (Sort -1) (Sort 0))) 100)
!(theory:derive Dependent (quote (has Nat (Sort "bad"))) 100)
!(theory:derive Common (quote (proves (Reflexive Falsehood) (Same Falsehood Falsehood))) 200)
!(theory:derive Common (quote (proves Unknown Foo)) 200)
!(theory:check Dependent (quote (has (Id zero Nat Nat) Nat)) 500)
!(theory:check Common (quote (proves $e (In EmptySet Infinity))) 500)
!(theory:check Common (quote (proves Initial)) 500)
!(theory:check Common (quote (proves Initial (In EmptySet Infinity))) 3)
!(theory:check Common (quote (proves Initial (In EmptySet Infinity))) "no")
!(theory:check Unknown (quote (proves Initial (In EmptySet Infinity))) 500)
!(theory:replay Common (quote (proves Initial (In EmptySet Infinity))) (quote (ByProof junk)) 200)
!(theory:derive Common (quote (proves (Reflexive 4) (Same 4 4))) 200)
!(theory:check Dependent (quote (has (Sort 2147483648) (Sort 1))) 100)
!(theory:check Common (quote (proves Initial (In EmptySet Infinity))) 0)
""", "(Outside level)", "(Outside level)", "(NotDerived Common)", "(NotDerived Common)",
               "(NotDerived Dependent)", "(Outside open)", "(Outside judgment)",
               "(Pending search)", "(Outside budget)", "(Outside theory)",
               "(Rejected article)", "(NotDerived Common)", "(Pending level)", "(Pending budget)")
    n += check(binary, IMPORT + """
!(bind! &q (quote (proves Initial (In EmptySet Infinity))))
!(bind! &p (theory:article (theory:derive Common &q 500)))
!(theory:check Common &q 500)
!(theory:replay Common &q &p 500)
!(theory:replay Common &q &p 1)
!(theory:replay Foundation &q &p 500)
!(theory:replay Compact &q &p 500)
!(theory:replay Common (quote (proves Initial (In Infinity EmptySet))) &p 500)
!(theory:check Common (quote (proves Initial (In Infinity EmptySet))) 500)
!(theory:check Dependent (quote (has (fn x Nat (Refl x)) (Pi y Nat (Id Nat y y)))) 1000)
""", "(Checked Common)", "(Checked Common)", "(Pending replay)", "(Checked Foundation)",
               "(Rejected article)", "(Rejected article)", "(NotDerived Common)", "(Checked Dependent)")
    # Committing to the first positive need not wait for a divergent
    # sibling. Exhaustive enumeration of the same question must stay open.
    n += check(binary, IMPORT + """
!(bind! &two "(step one)
  (transform here (take (goal (proves $p $a) $k)) (make (* $k)))
  (transform there (take (goal (proves $p $a) $k)) (make (goal (search $p) $k)))
  (transform on (take (goal (search $x) $k)) (make (goal (search (Succ $x)) $k)))")
!(bind! &q (theory:goal (quote (proves Initial (In EmptySet Infinity)))))
!(map-atom (1 2 10 100) $b (theory:query-program Common &two &q () True $b))
!(theory:query-program Common &two &q () False 100)
""", "((Pending search) (Replies (())) (Replies (())) (Replies (())))", "(Pending search)")
    # The source judgment computes binary powers. The huge exponent
    # needs 2^70+1 digits. No amount of partial exploration witnesses
    # its absence. Replay the small proof at both claimed endpoints.
    powers = compile_sources(binary, [("Powers", Path("langdef/lean/LeanLiterals.module"), "Literals")],
                             projection="gslt:compile-transform")["Powers"]
    exponent = '("Odd" ("Zero"))'
    for _ in range(70):
        exponent = f'("Even" {exponent})'
    n += check(binary, IMPORT + f"""
!(bind! &powers {json.dumps(powers)})
(= (ask $n $r)
   (let* (($q (quote (power ("Even" ("Odd" ("Zero"))) $n $r)))
          ((Command $text) (theory:command-text &powers (quote (goal $q (@ (answer yes)))))))
     $text))
!(car-atom (theory:path-select (ask {exponent} ("Odd" ("Zero"))) "first" 1000))
!(let* (($one ("Odd" ("Zero"))) ($two ("Even" $one))
        ($text (ask $one $two))
        ((Selected yes $trace $cost) (theory:path-select $text "first" 1000)))
   (Tests (theory:path-check $text $trace 1000)
          (theory:path-check (ask $one $one) $trace 1000)
          (theory:path-check $text $trace 1)))
""", "Interrupted", "(Tests (Replayed yes) Invalid (Pending replay))")
    return n


def revision(binary):
    """Same slots, different law: replay must depend on its content."""
    base = (ROOT / "langdef/relay/Material.module").read_text()
    old = 'ContainsEmpty . |- proves("Initial","In"("EmptySet","Infinity"));'
    new = 'ContainsEmpty . |- proves("Initial","Same"("EmptySet","EmptySet"));'
    assert base.count(old) == 1
    with tempfile.TemporaryDirectory() as work:
        changed = Path(work) / "Material.module"
        changed.write_text(base.replace(old, new))
        image = compile_views(binary, [("local", changed, "Common")])["local"]
    # Recompile exactly the same signature with a changed axiom. Give
    # its receiver the old, typed proof and the independent conclusion.
    return check(binary, IMPORT + f"""
!(bind! &change {image})
(= (ask-again $q)
   (let* (($p (theory:article (theory:derive Common $q 2000)))
          ($g (theory:goal $q)))
     (theory:review-in CommonProofs &change $g $p 2000 Check)))
!(ask-again (quote (proves Initial (In EmptySet Infinity))))
!(ask-again (quote (proves (Reflexive EmptySet) (Same EmptySet EmptySet))))
!(theory:inquire CommonProofs &change
   (quote (proves ("Initial") ("Same" ("EmptySet") ("EmptySet")))) Check 2000)
!(theory:check Common (quote (proves Initial (Same EmptySet EmptySet))) 2000)
""", "(Rejected article)", "(Checked CommonProofs)", "(Checked CommonProofs)", "(NotDerived Common)")


def synthesis(binary):
    # Hide every expected output. The answer has to come back through
    # the scoped decoder and then pass pinned replay at its original goal.
    script = QUESTIONS + """
(= (ask $p $q)
   (let* (($n (foldl-atom (theory:records (theory:modes $p)) -1 $arity $rule
                (if (== (index-atom $rule 1) (car-atom $q))
                    (- (size-atom (index-atom $rule 3)) 1) $arity)))
          ($xs (foldl-atom (range-atom 0 $n) (reverse $q) $acc $i (cdr-atom $acc))))
      (case (theory:infer $p (reverse $xs) 60000)
        (((Inferred $name $r)
          (case (theory:select $p (reverse $xs) 60000)
            (((Derived $profile $selected $article)
              (and (== $q $r) (and (== $profile $p) (== $q $selected))))
             ($bad $bad))))
         ($other $other)))))
"""
    sizes = {"Shared": 12, "Common": 4, "Foundation": 1, "Aczel": 3,
             "Compact": 6, "HOTG": 8, "Dependent": COUNTS["Dependent"]}
    for profile in sizes:
        suite = "across" if profile == "Dependent" else "cases"
        script += f"!(map-atom ({suite} {profile}) $q (ask {profile} $q))\n"
    check(binary, script, *["(" + " ".join(["True"] * size) + ")" for size in sizes.values()])
    check(binary, IMPORT + """
!(theory:show (theory:infer Dependent (quote (has (fn x Nat (Refl x)))) 500))
!(theory:show (theory:infer HOTG (quote (proves UniverseIn)) 500))
!(theory:show (theory:infer HOTG (quote (proves ClosedPower)) 500))
!(theory:show (theory:infer Dependent (quote (has (fn x Nat (quote x)))) 500))
""", '"Dependent ⊢ (fun x : Nat => (Refl x)) : (Π (x : Nat), (Id Nat x x))"',
          '"HOTG ⊢ (∀ x, (x ∈ (UnivOf x)))"',
          '"HOTG ⊢ (∀ x, ((Closed x) → (∀ y, ((y ∈ x) → ((Power y) ∈ x)))))"',
          "(NotDerived Dependent)")
    return 2 * sum(sizes.values()) + 4


def constructor_readings(binary):
    return check(binary, """
!(import! &self depth (Depth halve small-one small-zero))
!(import-as! &self mathematics math)
!(import! &self family)
!(bind! &m (math:freeze))
!(family:show (family:infer &m Depth small-one 60000))
!(family:show (family:infer &m (quote (Depth)) small-one 60000))
!(family:show (family:infer &m 2 small-one 60000))
!(family:show (family:infer &m () small-one 60000))
!(family:show (family:infer &m Missing small-one 60000))
!(family:show (family:infer &m Depth (quote (halve (succ zero) zero small-zero)) 60000))
!(family:show (family:infer &m Depth (quote (halve (succ zero) zero small-one)) 0))
!(family:show (family:infer &m Depth (quote (halve (succ zero) zero $u)) 60000))
!(family:show (family:infer &m Depth (quote (halve (succ zero) zero (Build FirstRow NoFields))) 60000))
!(family:show (family:infer &m Depth (quote (halve (succ zero) zero (small-one))) 60000))
""", '"depth::small-one : (depth::Depth 1 0)"', "(Outside constructor)", "(Outside names)", "(Outside empty)",
                 "(NotSelected (Missing) ())", "(NotDerived Dependent)", "(Pending budget)",
                 "(Outside open)", "(Outside ground)", "(Outside ground)")


def two_readings(binary):
    # Both verdicts refer to exactly the same term and expected type.
    # A native conversion judgment need not preserve a reduction path.
    script = QUESTIONS + """
!(import! &self judgment)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
(= (reading-status $result)
    (case $result
      (((Readings $q (Evidence Dependent $goal $proof $assignments)
                     (Judged $key $query (Checked $a))) Both)
       ((Readings $q (Evidence Dependent $goal $proof $assignments)
                     (Conversion (Judged $key $left (Checked $a))
                                 (Judged $key $right (Checked $b))
                                 (Judged $key $eq (Equal $t)))) Both)
       ((Readings $q (NotDerived Dependent) (Judged $key $query (Rejected $why $bad))) Neither)
       ((Readings $q (NotDerived Dependent) (Judged $key $query (Checked $a))) NativeOnly)
       ($other $other))))
!(map-atom (quote ((checks (Sort 1) (Sort 1)) (checks (fn n Nat Nat) (Pi n Bool (Sort 1))) (checks (Refl Nat) (Id (Sort 1) Nat Bool)) (checks (Refl zero) (Id Nat zero (succ zero))) (checks (Pair zero (Refl (succ zero))) (Sigma i Nat (Id Nat i i))) (checks (Pair (Sort 0) Nat) (Sigma i (Sort 0) (Sort 0))) (checks (IndG Nat (Params) (fn n (Id Nat n n)) (Cases (Case zero (Refl zero)) (Case succ (fn k (fn ih (J Nat k (fn j (fn path (Id Nat (succ k) (succ j)))) (Refl (succ k)) k k))))) (Indices) (succ zero)) (Id Nat (succ zero) (succ zero))) (checks (IndG Nat (Params) (fn n (Id Nat n n)) (Cases (Case zero (Refl (succ zero))) (Case succ (fn k (fn ih (J Nat k (fn j (fn path (Id Nat (succ k) (succ j)))) (Refl (succ k)) k ih))))) (Indices) (succ zero)) (Id Nat (succ zero) (succ zero))))) $q (reading-status (judgment:compare &m $q 60000)))
!(map-atom (cases Dependent) $q (reading-status (judgment:compare &m $q 60000)))
!(reading-status (judgment:compare &m (quote (has Nat (Sort 1))) 500))
"""
    check(binary, script, "(" + " ".join(["Neither"]*8) + ")",
          "(" + " ".join(["Both"] * CORE) + ")", "NativeOnly")
    return CORE + 9


def set_readings(binary):
    readings = (ROOT / "tests/relay/reading_cases.metta").read_text()
    n = check(binary, readings + """
!(import! &self theory)
!(let* ((($q $f $m $u) (reading:requests))
        ($art (theory:article (theory:derive HOTG $q 5000)))
        ($read (reading:replay $q $art 5000))
        ((Under $env $p $t) $read)
        ((Under $env2 $p2 $t2) (reading:present $u 5000)))
     (Compare (== $env $env2) (== $p $p2) (== $t $t2)
       (reading:laws-used $env) (reading:laws-used $env2)
       (reading:replay $u $art 5000) (reading:replay $q $art 0)))
!(map-atom (reading:goals) $q (theory:check Dependent $q 500000))
!(let (Under $env $p $t) (reading:present (set:no-self-members) 5000) (reading:laws-used $env))
!(reading:present (set:loop-claim EmptySet) 5000)
!(reading:present (hotg:power-claim) 0)
!(reading:present (quote (proves (Reflexive EmptySet) (Same EmptySet EmptySet))) 5000)
!(reading:present (quote (proves UniverseIn (All (fn n (In (UnivOf n) n))))) 5000)
""", "(Compare False True True (UniverseIn UniverseClosed ClosedPower) "
          "(UniverseIn UniverseClosed ClosedUnion) (Rejected article) (Pending budget))",
          "(" + " ".join(["(Checked Dependent)"]*4) + ")",
          "(SetInduction)", "(NotDerived HOTG)", "(Pending budget)",
          "(Unmapped Reflexive)", "(NotDerived HOTG)")
    return n + check(binary, """
!(import! &self theory)
!(map-atom (quote (        (checks (fn f (Pi k Nat (App (fn y Nat (Id Nat y y)) k)) zero)
                (Pi f (Pi k Nat (Id Nat k k)) Nat))
        (checks (Ann (App (fn x Nat Nat) zero) zero) Nat)
        (checks zero (App (fn x Nat Nat) (succ zero)))
(checks (fn f (Pi k Nat (App (fn y Nat (Id Nat y y)) k)) zero)
                (Pi f (Pi k Nat (Id Nat k zero)) Nat))
        (checks (fn f (Sort 0) zero) (Pi f (Sort 1) Nat))
        (checks (Ann (App (fn x Nat Nat) zero) zero) Bool)
        (checks zero (App (fn x Nat Bool) (succ zero))))) $q
   (case $q (((checks $p $t)
      (let ($status $value) (decons-atom (type:check $p $t))
       ($status (theory:check Dependent $q 60000)))))))
""", "(" + " ".join(["(Checked (Checked Dependent))"]*3 +
                    ["(Rejected (NotDerived Dependent))"]*4) + ")")


def shared(binary):
    # Every profile packs the same proof fields it exposes to the
    # caller. Unpack independently before checking at the given goal.
    n = 0
    for name in COUNTS:
        n += check(binary, QUESTIONS + f"""
!(let $name {name}
   (foldl-atom (across $name) True $ok $q
     (case (theory:shared $name $q 60000)
       (((Evidence $profile $goal (QDag $wire) (ProofFields $input $values))
          (case (theory:open-proof (QDag $wire))
            (((ByProof $target $call $fields)
              (and $ok (and (== $profile $name)
                   (and (== $input $call) (and (== $values $fields)
                      (== (theory:replay $profile $q (QDag $wire) 60000) (Checked $profile)))))))
             ($bad False))))
        ($bad False)))))
""", "True")
    return n + check(binary, IMPORT + """
!(bind! &id (quote (has (fn x Nat x) (Pi n Nat Nat))))
!(bind! &g (theory:shared Dependent &id 60000))
!(let (Evidence $id $goal $proof $sub) &g
    (== (theory:evidence Dependent &id $proof 60000) &g))
!(let (Evidence $id $goal $proof $sub) &g
    (theory:replay Dependent (quote (has (fn n Nat zero) (Pi n Nat Nat))) $proof 60000))
!(theory:shared Dependent &id 0)
!(theory:shared Dependent (quote (has zero Bool)) 60000)
""", "True", "(Rejected article)", "(Pending budget)", "(NotDerived Dependent)")


def dependencies(binary):
    targets = ("Common", "Foundation", "Aczel", "Compact", "HOTG")

    def row(rules, allowed):
        readings = " ".join(
            f"(At {t} (Checked {t}))" if t in allowed else f"(At {t} (Rejected article))"
            for t in targets)
        return f"(Uses ({rules}) ({readings}))"

    return check(binary, (ROOT / "examples/relay/proof_dependencies.metta").read_text(),
                 row("Refl", targets),
                 row("Refl", {"Aczel"}),
                 row("DecorationIn PairIn OrLeft Refl", {"Aczel"}),
                 row("ContainsEmpty", set(targets) - {"Compact"}),
                 "(Uses (MembershipInduction ImpIntro ImpElim AllElim) "
                 "(Checked HOTG) (Rejected article) (Rejected article))")


def domains(binary):
    return check(binary, """
!(import! &self theory)
!(import! &self watch)
!(bind! &id (quote (simpleHas (fn x Nat x) (Pi n Nat Nat))))
!(bind! &term (watch:invoice))
!(bind! &step (watch:law (watch:upfront) &term))
!(theory:check SimpleFunctions (quote (simpleType (Pi x Nat x))) 2000)
!(theory:check SimpleFunctions (quote (simpleHas (App (fn x Nat x) True) Nat)) 5000)
!(theory:check SimpleFunctions (quote (simpleHas (fn x Nat (Refl x)) (Pi i Nat (Id Nat i i)))) 5000)
!(theory:check Dependent (quote (checks (fn x Nat (Refl x)) (Pi i Nat (Id Nat i i)))) 5000)
!(theory:check SimpleFunctions &step 1500000)
!(theory:check Dependent &step 1500000)
!(theory:check Dependent (watch:path &term) 1500000)
!(theory:check SimpleFunctions &id 0)
!(bind! &paper (theory:article (theory:derive SimpleFunctions &id 5000)))
!(theory:replay SimpleFunctions (quote (simpleHas (fn x Nat zero) (Pi n Nat Nat))) &paper 5000)
""", *["(NotDerived SimpleFunctions)"] * 3, "(Checked Dependent)",
                 "(Outside judgment)", "(Checked Dependent)", "(Outside judgment)",
                 "(Pending budget)", "(Rejected article)")


def rule_profiles(binary):
    # Compare the same observation in two encodings. Asking for an
    # explanation separately may select a different derivation.
    n = 0
    for name in COUNTS:
        n += check(binary, QUESTIONS + f"""
!(import! &self article)
!(let $name {name}
   (foldl-atom (across $name) True $ok $q
     (let* (($plain (theory:article (theory:derive $name $q 60000)))
            ((Derived $n $g $compact) (theory:request $name $q 60000 (Shared Discover)))
            ($a (article:usage $name $q $plain 60000))
            ($b (article:usage $name $q $compact 60000)))
       (and $ok (and (== (car-atom $a) Rules) (== $a $b))))))
""", "True")
    return n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve(strict=True)
    for profile, n in COUNTS.items():
        check(binary, batch(profile), f"(Profile {profile} {n} True)")
    other = examples(binary) + controls(binary) + revision(binary) + synthesis(binary) + two_readings(binary)
    other += nested_sets(binary)
    other += positive_implications(binary)
    other += set_readings(binary)
    other += constructor_readings(binary)
    other += shared(binary)
    other += dependencies(binary)
    other += domains(binary)
    other += rule_profiles(binary)
    print(f"PASS: {sum(COUNTS.values())} GSLT questions including inherited cases; "
          f"{other} example and control observations")


if __name__ == "__main__":
    main()
