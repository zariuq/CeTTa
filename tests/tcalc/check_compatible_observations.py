#!/usr/bin/env python3
"""Exercise the public claim reader with and without compatible closure."""
import argparse
import json
from pathlib import Path
import subprocess

from check_transform_steps import alpha
from transform_program import ROOT, trees

HERE = Path(__file__).resolve().parent


def outgoing(term):
    return f"(outgoing {json.dumps(term)})"


def prove(source, relation, target):
    return f"(prove {json.dumps(source)} {json.dumps(relation)} {json.dumps(target)})"


def compatible(question):
    return f"(compatible {question})"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("cetta", "runner", "work"):
        parser.add_argument(arg, type=Path)
    options = parser.parse_args()
    binary, runner, work = options.cetta.resolve(), options.runner.resolve(), options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    script = ['!(import! &self "lib/tcalc_gslt_transform.metta")']
    cases = []

    def claim(question, *expected, page="compatible_observations", theory="Main"):
        source = HERE / f"{page}.module"
        target = work / f"request-{len(cases)}.tcalc"
        target.unlink(missing_ok=True)
        cases.append((question, target, expected, page))
        script.append(f'''!(case (gslt:compile-claim {json.dumps(str(source))} "{theory}" LNil {question})
          (((Compiled $rules $n $text) (fs:write {json.dumps(str(target))} $text)) ($fail $fail)))''')

    a, b, c = '"A"()', '"B"()', '"C"()'
    box, next_box = f'"Box"({a})', f'"Box"({c})'
    claim(outgoing(a), '("B")')
    claim(outgoing(box))
    claim(compatible(outgoing(box)), '("Box" ("B"))')
    claim(compatible(outgoing(f'"Focus"({a})')), '("C")', '("Focus" ("B"))')
    claim(compatible(outgoing(f'"Lam"(^v.{a})')), '("Lam" (x. ("B")))')
    claim(compatible(outgoing('"Values"(["C","A"])')), '("Values" ("C") ("B"))')
    # The outer observation cannot authorize a new context in a rule premise.
    claim(compatible(outgoing(f'"Focus"({c})')))
    claim(compatible(prove(box, "~>*", next_box)), '("Box" ("C"))')
    claim(prove(box, "~>*", next_box))
    claim(prove(a, "~>*", c), '("C")')
    claim(prove(a, "=", a), '("A")')
    claim(prove(a, "=", b))
    claim(f'(over ("T") (derive "local" ({json.dumps(a)})))', '(local ("A"))')

    page = dict(page="indexed_formation", theory="Families")
    empty = '"Nil"("Nat"())'
    full = '"Cons"("Nat"(),"Zero"(),"Zero"(),"Nil"("Nat"()))'
    result = '("Cons" ("Nat") ("Zero") ("Zero") ("Nil" ("Nat")))'
    claim(prove(empty, "~>", full), result, **page)
    claim(prove(empty, "~>*", full), result, **page)
    claim(prove('"ZeroAlias"()', "=", '"Zero"()'), '("Zero")', **page)
    claim(prove('"ZeroAlias"()', "=", '"Succ"("Zero"())'), **page)

    page = dict(page="dependent_steps", theory="Dependent")
    close = outgoing('"Close"(^n."Make"(n))')
    claim(close, '("Close" (v. ("Made" v)))', **page)
    claim(compatible(close), '("Close" (v. ("Made" v)))', **page)
    claim(outgoing('"Close"(^n."Made"(n))'), **page)

    p = subprocess.run([binary, "--lang", "petta", "--profile", "extended", "-e", "\n".join(script)],
                       text=True, capture_output=True, timeout=60, cwd=ROOT)
    assert not p.returncode and not p.stderr, (p.stdout, p.stderr)
    for request, target, expected, page in cases:
        assert target.is_file(), (request, p.stdout)
        forms = trees(target.read_text())
        assert all(t[0] in {"step", "native-binder", "transform", "collection",
                            "normal-carrier", "normal-cancel"} for t in forms[:-1])
        assert forms[-1][0] in {"focus", "walk", "convert", "goal", "compatible-focus", "compatible-walk"}
        reply = subprocess.run([runner, target], text=True, capture_output=True, timeout=10)
        assert not reply.returncode and not reply.stderr, (request, reply.stderr)
        *rows, end = trees(reply.stdout)
        assert end[0] == "explored" and ["finished", "true"] in end, (request, end)
        if page != "indexed_formation":  # A symmetric equation gives a finite cycle.
            assert ["cycle", "false"] in end, (request, end)
        answers = [alpha(v[1]) for tag, *items in rows if tag == "outcome" for v in items if v[0] == "answer"]
        assert sorted(answers) == sorted(alpha(trees(v)[0]) for v in expected), (request, answers)
    print(f"{len(cases)} public claims agreed on compatible steps, typed paths, conversion and local judgments")


if __name__ == "__main__":
    main()
