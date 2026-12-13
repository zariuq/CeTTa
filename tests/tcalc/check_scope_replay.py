"""Fresh names in sibling premises and authority to publish negative conclusions."""
from pathlib import Path
import subprocess
import sys
import tempfile


SCOPES = """(native-binder lam)
(telescope A (result Point))
(mode copy (in $v) (out $w) (sorts Point Point))
(infer Id (($v Point)) --- (copy $v $v))
(mode later (in))
(mode shadow (in))
(mode shared (in))
(mode crossed (in))
(mode formal (in))
(mode nested (in))
(infer Later
  (fresh ($a Point) (copy $a $a))
  (fresh ($b Point) (copy $b $v) (check (= $v $b))) --- (later))
(infer Shadow
  (fresh ($a Point) (copy $a $first))
  (fresh ($a Point) (copy $a $second) (check (= $second $a))) --- (shadow))
(infer Shared
  (fresh ($x Point) (fresh ($a Point) (copy $x $v))
                    (fresh ($b Point) (copy $v $x))) --- (shared))
(infer Crossed
  (fresh ($a Point) (copy $a $v))
  (fresh ($b Point) (copy $v $b)) --- (crossed))
(infer Formal (($v Point))
  (fresh ($a Point) (copy $a $a))
  (fresh ($b Point) (copy $b $v)) --- (formal))
(infer Nested
  (fresh ($root Point)
    (fresh ($a Point) (copy $a $a))
    (fresh ($b Point)
      (fresh ($c Point) (copy $c ($f $c)))
      (fresh ($d Point) (copy ($f $d) $d)))) --- (nested))
"""

NEGATIVE = """(mode possible (in))
(mode missing (in))
(infer Negative (absent (possible)) --- (missing))
(admit Write (read (publish)) (absent (possible)) --- Incorrect)
"""


# The first path applies a fresh function before its type is known.
# The same answer may have a later proof, or a later premise in the
# first proof may determine the missing type.
LATE = """(native-binder lam)
(telescope A (result Point))
(mode first (in))
(mode second (in))
(mode through (in))
(mode root (in))
(mode apply (in $v) (sorts Point))
(mode function (in $v) (sorts (Arrow Point Point)))
(infer First --- (first))
(infer Second (first) --- (second))
(infer App ($v) --- (apply $v))
(infer Function ($v) --- (function $v))
(infer Root (through) --- (root))
"""


WORD = """(store set)
(mode letter (in $v))
(mode word (in $v))
(infer First --- (letter A))
(infer Second --- (letter A))
(infer Repeat (letter $x) (letter $x) --- (word $x))
"""

CYCLE = """(store set)
(mode recognize (in $v))
(infer Start --- (recognize A))
(infer Again (recognize $x) --- (recognize $x))
"""

HYPOTHESES = """(store set)
(native-binder lam)
(mode letter (in $v))
(family local letter)
(family second letter)
(mode word (in))
(infer Repeat (fresh $p (with (local $p) (with (second $p) (letter $p)) (with (second $p) (letter $p)))) --- (word))
"""

FORMATION = """(telescope A (result Point))
(telescope Ok (result Point))
(telescope Bad (result Other))
(mode helper (in $u) (sorts Point))
(mode sub (in $u) (out $v) (sorts Point Point))
(mode top (in $u) (out $v) (sorts Point Point))
(mode no_sub (in))
(infer Helper ($u) --- (helper $u))
(infer Wrong (helper Bad) --- (sub A Ok))
(infer Good (helper A) --- (sub A Ok))
(infer Parent (sub $u $v) --- (top $u $v))
(infer No (absent (sub A)) --- (no_sub))
"""

OBSERVE = """(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "Ok" "T")
(rewrite "R1" (at "T" ("A") ~> ("Ok")))
(rewrite "R2" (at "T" ("A") ~> ("Ok")))
(mode obs (in $x) (out $y) (sorts "T" "T") (observe ~>))
(mode two (in $x) (out $y))
(infer Twice (obs $x $y) (obs $x $y) --- (two $x $y))
"""

TYPED = """(telescope A (result Point))
(telescope B (result Other))
(telescope Ok (result Point))
(mode need (in $x) (out $y))
(mode point (in $x) (sorts Point))
(mode other (in $x) (sorts Other))
(mode both (in))
(infer UP ($x) --- (point $x))
(infer UO ($x) --- (other $x))
(infer P1 (point $x) --- (need $x Ok))
(infer P2 (point $x) --- (need $x Ok))
(infer O (other $x) --- (need $x Ok))
(infer Check (fresh $x (need $x $y) (need $x $z)) --- (both))
"""

MEMBERS = """(signature (carrier args Bag))
(mode pick (in $xs) (out $y))
(mode run (in $xs) (out $y))
(infer Pick (read $e :in $xs :carrier Bag) --- (pick $xs $e))
(infer Once (pick $xs $y) --- (run $xs $y))
"""

def check_families(run):
    def proofs(program, goal, height, count, extent, sharing=""):
        name = goal.split()[0]
        trace = run(program, f"(derive ({goal}) (proofs {height}){sharing})")
        roots = [s for s in trace if s.startswith("(derivation ")]
        assert len(set(roots)) == len(roots) == count, trace
        assert f"(proofs {name} {extent} (rank {height}) (count {count}))" in trace, trace
        for proof in roots:
            result = run(program, f"(read-judgment {proof} (conclusion ({goal})))")
            assert result[0].startswith("(judgment-proof checked "), (proof, result)
        return roots

    for shared in ("", " (shared)"):
        roots = proofs(WORD, "word A", 2, 4, "complete", shared)
        assert sum("(parents 1 1)" in p for p in roots) == 2, roots
        proofs(HYPOTHESES, "word", 2, 4, "complete", shared)
        proofs(TYPED, "both", 3, 5, "complete", shared)
        proofs(MEMBERS, "run (Bag A A) A", 2, 2, "complete", shared)
        proofs(OBSERVE, 'two ("A") ("Ok")', 2, 4, "complete", shared)
    proofs(WORD, "word A", 1, 0, "pending")
    proofs(WORD, "word B", 4, 0, "complete")
    for height in range(1, 5):
        roots = proofs(CYCLE, "recognize A", height, height, "pending")
        assert sorted(p.count("(inference ") for p in roots) == list(range(1, height + 1))

    # A proof rejected at its own sort cannot displace a valid sibling,
    # refute absence, or authorize a change to the store.
    bad = FORMATION.replace("(infer Good (helper A) --- (sub A Ok))", "")
    commands = """(admit StoreNegative (read (fireNegative)) (absent (sub A)) --- Missing)
(admit StorePositive (read (firePositive)) (sub A Ok) --- Found)
(fire firePositive)
(fire fireNegative)
"""
    for program, answer, published in ((FORMATION, "answered", "Found"), (bad, "refused", "Missing")):
        for query in ("(query top A)", "(derive top A)", "(derive (top A Ok))"):
            assert run(program, query)[-1] == f"(queried top {answer})"
        writes = [s for s in run(program, commands) if s.startswith("(published ")]
        assert writes == [f"(published {published})"], writes
    [absence] = proofs(bad, "no_sub", 1, 1, "complete")
    assert run(FORMATION, f"(read-judgment {absence})") == ["(judgment-proof invalid)"]


def check(command, path):
    def run(program, commands):
        path.write_text(program + "\n" + commands + "\n")
        return subprocess.run([*command, path], text=True, capture_output=True,
                              check=True).stdout.splitlines()

    def derive(program, goal, hints=""):
        trace = run(program, f"(derive ({goal}){hints})")
        assert trace[-1] == f"(queried {goal} answered)", trace
        [proof] = [line for line in trace if line.startswith("(derivation ")]
        checked = run(program, f"(read-judgment {proof} (conclusion ({goal})))")
        assert checked[0].startswith("(judgment-proof checked "), checked
        return proof

    check_families(run)
    for name in ("later", "shadow", "shared", "nested"):
        proof = derive(SCOPES, name)
        if name == "later":
            # Use the first sibling's name in the second sibling's proof.
            forged = proof.replace("(arguments @1)", "(arguments @0)")
            assert forged != proof
            result = run(SCOPES, f"(read-judgment {forged})")
            assert result == ["(judgment-proof invalid)"], result
    for name in ("crossed", "formal"):
        trace = run(SCOPES, f"(derive ({name}))")
        assert trace[-1] == f"(queried {name} refused)", trace
        assert not any(line.startswith("(answer ") for line in trace), trace

    # The suggested identity may use the visible second name only.
    listed = SCOPES + """
(mode token (in $v) (sorts Point))
(family local token)
(mode emit (in) (out $w) (sorts Point))
(mode listed (in))
(infer Choose (($w Point)) --- (emit $w))
(infer Listed
  (fresh ($a Point) (copy $a $a))
  (fresh ($b Point) (with (local $b) (emit $y)) (check (= $y $b))) --- (listed))
"""
    proof = derive(listed, "listed", " (suggest (x. x))")
    binding = '("w" @1)'
    assert binding in proof, proof
    forged = proof.replace(binding, binding.replace("@1", "@0"))
    assert run(listed, f"(read-judgment {forged})") == ["(judgment-proof invalid)"]

    early = LATE + "(infer Early (fresh $f (apply (@apply $f A))) --- (through))"
    assert run(early, "(derive (root))")[-1] == "(queried root undecided)"
    late = early + "\n(infer Known (second) --- (through))"
    joint = LATE + "(infer Joint (fresh $f (apply (@apply $f A)) (function $f)) --- (through))"
    for hints in ("", " (suggest A)"):
        proof = derive(late, "root", hints)
        assert "@apply" not in proof and "(parents 1)" in proof, proof
        proof = derive(joint, "root", hints)
        assert "@apply" in proof and "(parents 1 2)" in proof, proof

    # Neither subproof knows the sort of f. They impose different
    # conditions on its result. Only the caller can separate them.
    tied = LATE.replace("(mode through (in))", "(mode through (in $f))").replace(
        "(infer Root (through) --- (root))",
        "(infer Root (fresh $f (through $f) (function $f)) --- (root))")
    tied += """
(telescope B (result Other))
(mode bad (in $v) (sorts Other))
(infer Bad ($v) --- (bad $v))
(infer Cycle (through $f) --- (through $f))
"""
    wrong = "(infer Wrong (bad (@apply $f A)) --- (through $f))"
    right = "(infer Right (apply (@apply $f A)) --- (through $f))"
    for order in ((wrong, right), (right, wrong)):
        proof = derive(tied + "\n".join(order), "root")
        assert "@apply" in proof and "(parents 1 2)" not in proof, proof
    assert run(tied + wrong, "(derive (root))")[-1] == "(queried root refused)"

    for test in ("(= $x A)", "(/= $x A)", "(= (Box $x) (Box A))"):
        source = NEGATIVE + f"(infer Test (check {test}) --- (possible))"
        proof = derive(source, "possible", " (suggest A B)")
        assert "(instance " in proof, proof

    closed = NEGATIVE + "(infer Test (check (= A B)) --- (possible))"
    proof = derive(closed, "missing")
    for guard in ("(= $x A)", "(/= $x B)", "(apart $x B)", "(< $x 2)",
                  "(<= 1 $x)", "(kind $x name)", "(= (Box $x) (Box A))"):
        program = NEGATIVE + f"(infer Test (check {guard}) --- (possible))"
        result = run(program, "(query possible)\n(query missing)\n(fire publish)")
        assert result == ["(queried possible undecided)", "(queried missing undecided)",
                          "(fired publish undecided)"], (guard, result)
        replay = run(program, f"(read-judgment {proof})")
        assert replay == ["(judgment-proof undecided)"], (guard, replay)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "scope.tcalc"
        check([sys.argv[1], "--lang", "tcalc", "--space-engine", "native"], source)
        if len(sys.argv) > 2:
            check([sys.argv[2]], source)
    print("PASS: lexical ancestry, alternative proofs, sibling replay and open guards at publication")
