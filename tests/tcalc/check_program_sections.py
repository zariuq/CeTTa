#!/usr/bin/env python3
"""Section roles survive reading, execution and passage through a MeTTa host."""

import argparse
import json
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples/roles.tcalc"
RECEIVE = ROOT / "examples/receive_code.tcalc"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    args.work.mkdir(parents=True, exist_ok=True)

    def run(text, *, reject=None):
        source = args.work / "input.tcalc"
        source.write_text(text)
        p = subprocess.run([binary, "--lang", "tcalc", source.resolve()], cwd=ROOT,
                           text=True, capture_output=True)
        if reject is not None:
            assert p.returncode == 2 and reject in p.stderr and not p.stdout, (text, p)
        else:
            assert p.returncode == 0 and not p.stderr, (text, p)
        return p.stdout

    def outcomes(text):
        result = run(text)
        assert "(finished true)" in result, result
        return [line for line in result.splitlines() if line.startswith("(outcome ")]

    # A directive spelling in the space is an ordinary term even when it
    # would make sense as a declaration. Compare every field of the run.
    flat = """(step one) (space multiset)
(water) (put (step 1)) (put (mode fast))
(put (@ (await (take (tea)) (make (coffee)))))
(transform step (take (water) (step 1)) (make (tea)))"""
    expected = "(outcome (@ (await (take (tea)) (make (coffee)))) (mode fast) (tea))"
    assert outcomes(EXAMPLE.read_text()) == [expected]
    assert run(EXAMPLE.read_text()) == run(flat)

    def translate(path, target):
        return subprocess.run([binary, "--translate", "--lang", "tcalc", "--lang", "tcalc",
                               "--syntax", target, path.resolve()], cwd=ROOT, text=True, capture_output=True)

    # Both writers must preserve all sections. The rho spelling carries
    # the execution settings in a comment.
    for notation in ("chr", "rho"):
        written = translate(EXAMPLE, notation)
        assert written.returncode == 0 and not written.stderr, written
        path = args.work / f"roles.{notation}"
        path.write_text(written.stdout)
        back = translate(path, "tcalc")
        assert back.returncode == 0 and not back.stderr, back
        if notation == "rho":
            assert written.stdout.startswith("// profile: step=one;space=multiset\n"), written
            assert run("(step one) (space multiset)\n" + back.stdout) == run(flat)
        else:
            assert run(back.stdout) == run(flat)
    invalid = args.work / "bad.chr"
    invalid.write_text(":- spaec(set).\n")
    refused = translate(invalid, "tcalc")
    assert refused.returncode == 2 and "unknown CHR directive" in refused.stderr and not refused.stdout, refused

    # A stored description may be read, taken or made without being fired.
    assert outcomes("""(tcalc
      (transforms (halt (take (transform $name $a $b)) (make (name $name))))
      (space multiset (transform brew (take (water)) (make (tea))) (water))
      (policy (step one)))""") == ["(outcome (name brew) (water))"]
    assert outcomes("""(tcalc (policy (step one)) (space multiset (go) (water))
      (transforms (mode (take (go)) (make (transform brew (take (water)) (make (tea)))))))""") == [
        "(outcome (transform brew (take (water)) (make (tea))) (water))"]

    # A space shares its unknowns. Each transform has its own scope.
    assert outcomes("(tcalc (space multiset (a $x) (pair $x $x)) (policy (step one)))") == [
        "(outcome (a ?0) (pair ?0 ?0))"]
    assert outcomes("""(tcalc (policy (step one))
      (transforms (space (take (body (x. (@apply $p x)))) (make (@apply $p a))))
      (space multiset (body (x. (Pair x (y. x))))))""") == ["(outcome (Pair a (y. a)))"]
    twice = """(tcalc (policy (step one)) (space multiset (x) (x))
      (transforms (run (take (x) (x)) (make (two)))))"""
    assert outcomes(twice) == ["(outcome (two))"]
    assert outcomes(twice.replace("multiset", "set")) == ["(outcome (x))"]

    # A quotation can be passed through a binder before the receiver it
    # describes is active. Each delivery consumes exactly one occurrence.
    code = RECEIVE.read_text()
    states = [s for s in run(code).splitlines() if s.startswith("(state ")]
    assert len(states) == 3 and states[1:] == [
        "(state (await (x. (clauses (take (send water x)) (make (cup x))))) (send water spring))",
        "(state (cup spring))",
    ], states
    receiver = "(await (take (send install $p)) (make (* $p)))"
    inert = code.replace(receiver, f"(@ {receiver})")
    assert run(inert).count("(state ") == 1
    choice = code.replace("(observe run)", "(observe outcomes)").replace(
        "(send water spring)", "(send water spring) (send water rain)")
    assert sorted(outcomes(choice)) == [
        "(outcome (cup rain) (send water spring))",
        "(outcome (cup spring) (send water rain))",
    ]

    theory = '(result-sort "a" "T") (result-sort "b" "T") (rewrite step (at "T" ("a") ~> ("b")))'
    for left, right, verdict in [("a", "b", "proved"), ("b", "a", "refused")]:
        goal = f'(prove "T" ("{left}") ~> ("{right}"))'
        result = run(f"(tcalc (theory {theory}) (queries {goal}))")
        assert result == run(f"{theory}\n{goal}") and f"(proof {verdict} " in result, result
    result = run("""(tcalc (theory (mode says (in) (out $word)) (infer first --- (says "Tea")))
                     (queries (query says)))""")
    assert '(answer says (arguments "Tea")' in result and "(queried says answered)" in result, result
    for notation in ("chr", "rho"):
        refused = translate(args.work / "input.tcalc", notation)
        assert refused.returncode == 2 and "theory" in refused.stderr and not refused.stdout, refused

    for section, reason in [
        ("(transfroms (brew (make (tea))))", "2:3: expected"),
        ("(theory (transfrom brew (make (tea))))", "2:11: unknown"),
        ("(theory (step one))", "belongs in policy"),
        ("(theory (query missing))", "belongs in queries"),
        ("(policy (mystery one))", "expected an execution option"),
        ("(queries (a))", "expected a question"),
        ("(space set) (space multiset)", "twice"),
        ("(transforms (step (make)) (step (make)))", "already declared"),
        ("(transforms (bad (maek (tea))))", "2:20: expected take, read, ports, make"),
        ("(transforms ())", "an entry of transforms"),
        ("(space unknown)", "multiset or set"),
    ]:
        run(f"(tcalc\n  {section})", reject=reason)
    for mixed in ["(x) (tcalc (space set))", "(tcalc (space set)) (x)"]:
        run(mixed, reject="only top-level form")

    # Exercise the actual load / handoff boundary, including the host
    # profiles where transform is itself an operation.
    for lang, library in [("he", "tcalc"), ("petta", "(library tcalc)")]:
        source = args.work / f"{lang}.metta"
        source.write_text(f'!(import! &self {library})\n'
                          f'!(let $p (tcalc:load {json.dumps(str(EXAMPLE))}) '
                          '(let $r (tcalc:outcomes $p "") (index-atom $r 1)))\n'
                          f'!(let $r (tcalc:outcomes {EXAMPLE.read_text()} "") (index-atom $r 1))\n'
                          f'!(let $p (tcalc:load {json.dumps(str(RECEIVE))}) '
                          '(let $r (tcalc:outcomes $p "") (index-atom $r 3)))\n')
        # Inspect a halted space. A self-firing atom cannot answer a
        # different pattern merely because it would have a step by itself.
        with source.open("a") as out:
            out.write("""
!(let $r (tcalc:query ((step one) (halt (h)) (h) (await (make (tea)))) "" (missing)) (index-atom $r 1))
!(let $r (tcalc:query ((step one) (halt (h)) (h) (await (make (tea)))) "" (await $body)) (index-atom $r 1))
!(let $r (tcalc:step ((step one)) "" ((await (take (go)) (make (tea))) (go))) (index-atom $r 1))
!(let $r (tcalc:outcomes ((step one) (op @) (val 7) (transform test (take (val ($h $x))) (read (op $h)) (make (got $x)))) "") (index-atom $r 1))
!(let $r (tcalc:outcomes ((step one) (val (@ (cup a))) (transform t (take (val (@ ($h $x)))) (make (got $h $x)))) "") (index-atom $r 1))
!(let $r (tcalc:outcomes ((step one) (op @) (transform t (take (op $h)) (make ($h (* a))))) "") (index-atom $r 1))
""")
        for flags in [[], ["--profile", "extended"]]:
            p = subprocess.run([binary, "--lang", lang, *flags, source.resolve()],
                               cwd=ROOT, text=True, capture_output=True, check=True)
            answers = [expected, expected, "(state (cup spring))",
                       "(answers (outcome (await (make (tea))) (h)))",
                       "(answers (outcome (await (make (tea))) (h)) (await (make (tea))))",
                       "(successor (tea))", "(outcome (op @) (val 7))",
                       "(outcome (got cup a))", r"(outcome (\@ (* a)))"]
            rows = ["[()]"] + [f"[{s}]" for s in answers] if lang == "he" else ["true", *answers]
            assert p.stdout.splitlines() == rows and not p.stderr, (lang, flags, p)
    print("Program sections preserve data, scopes, answers and host handoff.")


if __name__ == "__main__":
    main()
