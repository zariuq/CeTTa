#!/usr/bin/env python3
"""A path, conversion or typed choice may occur beneath a negative judgment."""
import argparse
from itertools import product
import json
from pathlib import Path
import subprocess

from check_transform_steps import alpha
from transform_program import ROOT, check_program, trees


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("host", "runner", "work"):
        parser.add_argument(name, type=Path)
    opt = parser.parse_args()
    work = opt.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    file = work / "run.tcalc"
    programs = {}
    module = "tests/tcalc/observed_commands.module"
    for host in ("petta", "he"):
        script = ['!(import! &self "lib/tcalc_gslt_transform.metta")']
        pages = ("Tested", "Same", "Looping")
        for t in pages:
            target = work / f"{host}-{t}.tcalc"
            target.unlink(missing_ok=True)
            script.append(f'''!(case (gslt:compile-transform "{module}" "{t}" LNil)
                   (((Compiled $rules $frames $text) (fs:write {json.dumps(str(target))} $text))
                    ($fault $fault)))''')
        p = subprocess.run([opt.host.resolve(), "--lang", host, "--profile", "extended", "-e", "\n".join(script)],
                           cwd=ROOT, timeout=60, text=True, capture_output=True)
        assert not p.returncode and not p.stderr, (p.returncode, p.stderr[-300:])
        for t in pages:
            target = work / f"{host}-{t}.tcalc"
            assert target.is_file(), (t, p.stdout[-300:])
            program = target.read_text()
            check_program(program, module, t)
            assert program == programs.setdefault(t, program), (host, t)

    tests = 0

    def test(page, question, expected):
        nonlocal tests
        file.write_text(programs[page] + "\n" + question + "\n")
        p = subprocess.run([opt.runner.resolve(), "budget=250000", file], cwd=ROOT, timeout=10,
                           text=True, capture_output=True)
        assert not p.returncode and not p.stderr, (question, p.stderr)
        rows = trees(p.stdout)
        assert rows[-1][0] == "explored" and ["finished", "true"] in rows[-1], (question, rows[-1])
        got = {alpha(atom[1]) for row in rows if row[0] == "outcome" for atom in row[1:] if atom[0] == "answer"}
        assert got == {alpha(trees(x)[0]) for x in expected}, (question, got, expected)
        tests += 1

    def prop(page, claim, holds):
        test(page, f"(goal ({claim}) (@ (answer yes)))", ["yes"] if holds else [])

    a, b, c, stop = ('("' + x + '")' for x in ("A", "B", "C", "Stop"))
    starts = {a: b, b: c, f'("Enter" {b})': a}
    for t in (a, b, c, stop, f'("Enter" {a})', f'("Enter" {b})'):
        next_values = [starts[t]] if t in starts else []
        visit = [t]
        while visit[-1] in starts:
            visit.append(starts[visit[-1]])
        for op, expected in (("next", next_values), ("short", next_values), ("path", visit)):
            test("Tested", f'(goal ({op} {t} $t) (@ (answer $t)))', expected)
        test("Tested", f'(focus "T" (e. {t}) (r. (@ (answer (@apply r unit)))))', next_values)
        for op in ("reaches", "reachable"):
            prop("Tested", f"{op} {t}", c in visit)
        prop("Tested", f"clear {t}", c not in visit)
        for op in ("stuck", "stranded"):
            prop("Tested", f"{op} {t}", not next_values)
        prop("Tested", f"guarded {t}", t == a)
        prop("Looping", f"missing {t}", t != stop)
    test("Tested", "(goal (guess $r) (@ (answer $r)))", ['("On")', '("Off")'])
    prop("Tested", "impossible", False)
    prop("Tested", "stop", True)
    for x, y in product((a, b, c), repeat=2):
        same = (x == c) == (y == c)
        prop("Same", f"same {x} {y}", same)
        prop("Same", f"far {x} {y}", not same)
    for v in (a, b, c):
        test("Same", f"(goal (is {v} $r) (@ (answer $r)))", [a, b] if v != c else [c])
    print(f"{tests} exact answers, including negative observations and cycles")


if __name__ == "__main__":
    main()
