#!/usr/bin/env python3
"""Check dependent judgments in plain CeTTa under two sort profiles."""

import argparse
from pathlib import Path
import subprocess

from check_contextual_gslt import run
from check_formation_profiles import check_profiles


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("lf", nargs="?", type=Path, help="declarations emitted from the standard LF profile")
    parser.add_argument("coc", nargs="?", type=Path, help="declarations emitted from the CoC profile")
    parser.add_argument("work", type=Path)
    parser.add_argument("--lean-root", type=Path, help="read both profiles from the Mettapedia Lean project")
    args = parser.parse_args()
    if bool(args.lf) != bool(args.coc) or bool(args.lf) == bool(args.lean_root):
        parser.error("supply both profile files or use --lean-root")
    binary = args.cetta.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    if args.lean_root:
        emitter = Path(__file__).resolve().with_name("logical_framework_profiles.lean")
        def declarations(profile):
            target = work / f"{profile}-sorts.tcalc"
            with target.open("w") as out:
                subprocess.run(["lake", "env", "lean", "--run", emitter, profile],
                               cwd=args.lean_root, stdout=out, check=True)
            return target
        args.lf, args.coc = declarations("lf"), declarations("coc")

    check_profiles(binary, work / "profiles", (args.lf.read_text(), args.coc.read_text()))
    fixtures = Path(__file__).with_name("logical_framework")
    rules = (fixtures / "dependent.tcalc").read_text()

    def observe(name, program, queries, budget=85000):
        path = work / f"{name}.tcalc"
        path.write_text(program + "\n" + queries)
        return run(binary, "--lang", "tcalc", "--profile", f"budget={budget}", path).splitlines()

    def verdicts(output):
        return [line for line in output if line.startswith("(queried ")]

    lean = rules + (fixtures / "lean.tcalc").read_text()
    lean_result = observe("lean", lean, '''
(query typing (Lam (Sort Zero) (A. (Lam A (x. x))))
       (out (Pi (Sort Zero) (B. (Pi B (y. B))))))
(query typing (Lam (Sort Zero) (A. (Lam A (x. A))))
       (out (Pi (Sort Zero) (B. (Pi B (y. B))))))
(query typing (Sort Invalid))
(query beta (App (Lam (Sort (Succ Zero)) (x. x)) (Sort Zero))
       (out (Sort Zero) (Sort (Succ Zero))))
(query beta (App (Lam (Sort (Succ Zero)) (x. x)) (Sort Zero))
       (out (Sort Zero) (Sort Zero)))
(query beta (App (Lam (Sort (Succ Zero)) (x. (Sort Zero))) (Sort (Succ Zero))))
(query typing (App (Lam (Sort (Succ Zero)) (X. (Lam X (x. x)))) (Sort Zero))
       (out (Pi (Sort Zero) (x. (Sort Zero)))))
(query beta (App (Lam (Sort (Succ Zero)) (X. (Lam X (x. x)))) (Sort Zero))
       (out (Lam (Sort Zero) (x. x)) (Pi (Sort Zero) (x. (Sort Zero)))))
''')
    assert verdicts(lean_result) == [
        "(queried typing answered)", "(queried typing refused)", "(queried typing refused)",
        "(queried beta answered)", "(queried beta refused)", "(queried beta refused)",
        "(queried typing answered)", "(queried beta answered)",
    ], lean_result
    assert sum(line.startswith("(answer ") for line in lean_result) == 4, lean_result
    assert any(" assumption (parents)" in line for line in lean_result), lean_result
    assert any(" Lam (parents " in line for line in lean_result), lean_result

    signature = rules + (fixtures / "dedukti.tcalc").read_text()
    dedukti = signature + args.lf.read_text()
    lf = observe("dedukti", dedukti, '''
(query typing (Lam (Const "nat") (n. (Lam (App (Const "family") n) (x. x))))
       (out (Pi (Const "nat") (i. (Pi (App (Const "family") i) (y. (App (Const "family") i)))))))
(query typing (Lam (Const "nat") (n. (Lam (App (Const "family") n) (x. n))))
       (out (Pi (Const "nat") (i. (Pi (App (Const "family") i) (y. (App (Const "family") i)))))))
(query beta (App (Lam (Const "nat") (x. x)) (Const "zero")) (out (Const "zero") (Const "nat")))
(query beta (App (Lam (Const "nat") (n. (Lam (App (Const "family") n) (x. x)))) (Const "zero"))
       (out (Lam (App (Const "family") (Const "zero")) (h. h))
            (Pi (App (Const "family") (Const "zero")) (h. (App (Const "family") (Const "zero"))))))
(query beta (App (Lam (Const "nat") (n. (Lam (App (Const "family") n) (x. x)))) (Const "zero"))
       (out (Lam (App (Const "family") (Const "zero")) (h. h))
            (Pi (App (Const "family") (Const "one")) (h. (App (Const "family") (Const "one"))))))
(query typing (Sort Kind))
''')
    assert verdicts(lf) == [
        "(queried typing answered)", "(queried typing refused)", "(queried beta answered)",
        "(queried beta answered)", "(queried beta refused)", "(queried typing refused)",
    ], lf

    type_parameter = '''(query typing (Lam (Sort Type) (A. (Lam A (x. x))))
       (out (Pi (Sort Type) (B. (Pi B (y. B))))))\n'''
    assert verdicts(observe("lf-universe", dedukti, type_parameter)) == ["(queried typing refused)"]
    coc = signature + args.coc.read_text()
    assert verdicts(observe("coc-universe", coc, type_parameter)) == ["(queried typing answered)"]

    pending = observe("pending", '''
(mode pick (in $term) (out $answer))
(mode dive (in $term) (out $answer))
(infer Infinite-branch (dive (Succ $n) $result) --- (dive $n $result))
(infer First-answer --- (pick Input Yes))
(infer Other-answers (dive Zero $result) --- (pick Input $result))
''', '''
(query pick Input (out Yes))
(query pick Input (out Missing))
''', budget=60)
    assert verdicts(pending) == ["(queried pick answered)", "(queried pick incomplete)"], pending

    # A query may ask for an output and must report its substitution.
    # A loose index has no binder, and formation still needs a closed claim.
    output = observe("open-expectation", lean, "(query typing (Sort Zero) (out $unbound))")
    assert verdicts(output) == ["(queried typing answered)"], output
    assert [s for s in output if s.startswith("(answer ")] == [
        "(answer typing (arguments (Sort (Succ Zero))) (instance ($unbound (Sort (Succ Zero)))) (evidence 3))"
    ], output
    assert "(evidence 3 Sort (parents 2))" in output, output
    for label, command, reason in (
        ("loose-expectation", "(query typing (Sort Zero) (out ^0))", "bound variable is outside its binder"),
        ("open-formation", "(form-judgment (typing (Sort Zero) $unbound))", "an argument here has no unknown"),
        ("open-suggestion", "(derive (typing (Sort Zero) (Sort (Succ Zero))) (suggest $unbound))",
         "suggested terms must be closed"),
    ):
        malformed = work / f"{label}.tcalc"
        malformed.write_text(lean + "\n" + command + "\n")
        error = subprocess.run([binary, "--lang", "tcalc", malformed], text=True, capture_output=True)
        assert error.returncode and reason in error.stderr and not error.stdout, error
    print("The same scoped rules check dependent judgments and typed beta under both profiles.")


if __name__ == "__main__":
    main()
