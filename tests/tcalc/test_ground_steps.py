#!/usr/bin/env python3
"""Check positive productivity and the fixed-endpoint step projection."""
import argparse
import json
from pathlib import Path
import tempfile

from check_transform_corpus import COMPILER, FIXTURES, ground_projection
from direct_observations import Probe, no_answer, one
from test_gslt_diagnostics import invoke
from transform_program import check_program


SOURCE = """
Module Decisions {
  Theory Chain() {
    Types { T; }
    Terms {
      A . |- "a" : T; B . |- "b" : T; C . |- "c" : T;
      X . |- "x" : T; Y . |- "y" : T; End . |- "end" : T;
    }
    Rewrites {
      Again . | (A) ~> (End) |- (A) ~> (End);
      First . | (B) ~> (End) |- (A) ~> (End);
      Second . | (C) ~> (End) |- (B) ~> (End);
      Seed . |- (C) ~> (End);
      Left . | (Y) ~> (End) |- (X) ~> (End);
      Right . | (X) ~> (End) |- (Y) ~> (End);
    }
  }
  Theory Distinct() {
    Types { T; }
    Terms {
      A . |- "a" : T; B . |- "b" : T; C . |- "c" : T;
      X . |- "x" : T; Y . |- "y" : T; D . |- "d" : T;
    }
    Equations {
      Outer . | (A) ~> (B) |- (X) = (A);
      Inner . | (A) ~> (D) |- (A) = (Y);
    }
    Rewrites {
      Direct . |- (A) ~> (D);
      Other . |- (Y) ~> (B);
    }
  }
}
"""


def compile_page(options, folder, module, theory):
    path = folder / (module.stem + theory + ".tcalc")
    script = f'''!(import! &self "{COMPILER}")
!(import! &self fs)
!(println! (case (gslt:compile-transform {json.dumps(str(module))} "{theory}" LNil)
   (((Compiled $rules $n $text) (let () (fs:write {json.dumps(str(path))} $text) (+ $rules $n)))
    ($bad $bad))))'''
    count = invoke(options.binary, "--lang", options.language, "--profile", "extended",
                   "--no-results", "-e", script).strip()
    assert count.isdecimal() and path.is_file(), (module, count)
    page = path.read_text()
    check_program(page, module, theory, int(count))
    assert "decision_" not in page
    return page


def exercise(options, folder):
    source = folder / "Decisions.module"
    source.write_text(SOURCE)
    questions = []
    probe = Probe(options.binary, folder / "facts", 30000, 10, None, "decision")

    def decide(page, role, sort, left, right, *required):
        goal = one(f'(prove "{sort}" {left} ~> {right})')
        program, request = ground_projection(options, folder / role, page, goal)
        questions.append((program, request))
        if required:
            found = probe.witness(role, program, request)
            for name in required:
                assert json.dumps(name) in found.steps, (name, found.steps)
        else:
            no_answer(options.binary, program, request, 30000, 10)
        return program

    chain = compile_page(options, folder, source, "Chain")
    # Two positive steps above the base must survive, even beside a
    # self-recursive clause. A mutual component without a base cannot fire.
    ok = decide(chain, "reachable", "T", '("A")', '("End")', "First", "Second", "Seed")
    for preserved in ("Left", "Right", "Again"):
        assert f'(transform "{preserved}"' in ok
    assert 'decision_supported "B"' in ok and 'decision_supported "C"' in ok
    decide(chain, "unreachable", "T", '("X")', '("End")')
    decide(chain, "unreachable-other", "T", '("Y")', '("End")')

    distinct = compile_page(options, folder, source, "Distinct")
    # The proof needs A -> B and A -> D simultaneously. Suppressing a
    # repeated subject alone would lose the only proof of this step.
    decide(distinct, "two-outputs", "T", '("X")', '("B")', "Direct", "Other", "decision_finish")
    decide(distinct, "cycle", "T", '("X")', '("C")')
    names = compile_page(options, folder, FIXTURES / "modules/refused_unbound.module", "")
    arg = '("n:next" ("n:a"))'
    hit = decide(names, "supplied", "Node", arg, '("n:next" ((Free "Node") "z"))',
                 "next-any", "decision_parameter.0")
    plain = decide(names, "constructed", "Node", arg, '("n:a")', "next-any")
    assert '"z"' in hit and '"z"' not in plain and "decision_parameter" not in plain
    script = f'''!(import! &self "{COMPILER}")
!(println! (gslt:ground-step (Compiled 0 0 "(step one)") "T" "a" "$variable"))
!(println! (decision:names LNil
    (image:read "(x. ((Free (\\"F\\" x)) \\"a\\")) (x. ((Free \\"T\\") \\"x\\"))" "param_")))'''
    invalid, scoped = invoke(options.binary, "--lang", options.language, "--profile", "extended",
                             "--no-results", "-e", script).splitlines()
    assert invalid.startswith('(gslt:invalid "a ground step needs fixed endpoints" ')
    assert one(scoped) == ["LCons", ["Parameter", json.dumps('"T"'), json.dumps('((Free "T") "x")')], "LNil"]

    # One field determines f. Its sibling tests f[z,z] on the
    # diagonal. The structural match is sound in either field order.
    equations = compile_page(options, folder, FIXTURES / "scoped_equations.module", "")
    full = '(x. (y. ("Pair" x y)))'
    diagonal = '(z. ("Pair" z z))'
    for label, term, head in [("Before", f'("Other" {diagonal} {full})', "Second"),
                              ("After", f'("Two" {full} {diagonal})', "First")]:
        target = f'("{head}" (u. (v. ("Pair" v u))))'
        forward = f'(exchange (e. "T") (e. {term}) (r. (@ (answer (@apply r unit)))))'
        found = probe.witness(label, equations, forward, target)
        assert f".{label}\"" in found.steps
        probe.require(label + "-diagonal", equations, forward.replace(diagonal, '(z. ("A"))'), False)
        backward = f'(exchange (e. "T") (e. {target}) (r. (@ (answer (@apply r unit)))))'
        probe.witness(label + "-reverse", equations, backward, term)
    return questions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--timeout", type=float, default=75)
    options = parser.parse_args()
    options.binary = options.binary.resolve(strict=True)
    options.work.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=options.work.resolve()) as directory:
        prior = None
        for options.language in ("petta", "he"):
            folder = Path(directory) / options.language
            folder.mkdir()
            result = exercise(options, folder)
            assert prior is None or result == prior
            prior = result
    print("Both hosts agreed on positive support, ground obligations and free arguments.")


if __name__ == "__main__":
    main()
