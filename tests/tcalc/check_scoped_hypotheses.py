#!/usr/bin/env python3
"""Exercise local facts through the module compiler and native Transform."""
import argparse
import json
from pathlib import Path
from itertools import product
import subprocess

from transform_program import ROOT, check_program, compile_module, trees

PAGE = Path(__file__).with_name("scoped_hypotheses.module").resolve()
A, B = '("A")', '("B")'


def ask(runner, program, request, *, cycle=False):
    p = subprocess.run([runner, "/dev/stdin"], text=True, capture_output=True,
                       input=program + "\n" + request + "\n", timeout=10)
    assert p.returncode == 0 and not p.stderr, (request, p.stderr, p.stdout[-500:])
    *rows, end = trees(p.stdout)
    assert end[0] == "explored" and ["finished", "true"] in end and ["cycle", str(cycle).lower()] in end, (request, end)
    return [atom[1] for kind, *items in rows if kind == "outcome"
            for atom in items if atom[0] == "answer"]


def claims(runner, program, cases):
    for call, yes in cases:
        got = ask(runner, program, f"(goal ({call}) (@ (answer yes)))")
        assert got == (["yes"] if yes else []), (call, got)


def proofs(binary, runner, work):
    script = ['!(import! &self "lib/tcalc_gslt_proofs.metta")']
    targets = []
    for method in ("compile-with-proofs", "compile-recording"):
        dest = work / f"{method}.tcalc"
        dest.unlink(missing_ok=True)
        targets.append(dest)
        script.append(f'''!(case (gslt:{method} {json.dumps(str(PAGE))} "Calls" LNil)
          (((Compiled $rules $n $text) (fs:write {json.dumps(str(dest))} $text)) ($fail $fail)))''')
    p = subprocess.run([binary, "--lang", "petta", "--profile", "extended", "-e", "\n".join(script)],
                       cwd=ROOT, text=True, capture_output=True, timeout=30)
    assert not p.returncode and not p.stderr and all(d.is_file() for d in targets), p
    verify, record = (d.read_text() for d in targets)
    for path, code in zip(targets, (verify, record)):
        check_program(code, PAGE, path.stem)
    # The assumed proof is a function argument. Replacing it by a proof
    # of allowed(A) must fail even when the value "A" agrees.
    right = f'("proof:Indirect" {A} (p. ("proof:Via" ("proof:Forward" p))))'
    wrong = right.replace('Forward" p', 'Forward" ("proof:Base")')
    claims(runner, verify, [
        (f"indirect {right} {A} {A}", True), (f"indirect {right} {A} {B}", False),
        (f"indirect {wrong} {A} {A}", False),
        ('outer ("proof:Outer" (u. (p. (v. ("proof:Via" ("proof:Forward" p))))))', True),
    ])
    [proof] = ask(runner, record, f"(goal (indirect {A} {A} $p) (@ (answer $p)))")
    binder = proof[2][0]
    assert binder.endswith(".") and proof == trees(right.replace("p.", binder).replace(
        'Forward" p', 'Forward" ' + binder[:-1]))[0], proof
    assert not ask(runner, record, f"(goal (indirect {A} {B} $p) (@ (answer $p)))")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("cetta", "runner", "work"):
        parser.add_argument(arg, type=Path)
    options = parser.parse_args()
    binary, runner, work = options.cetta.resolve(), options.runner.resolve(), options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    def build(theory):
        return compile_module(binary, work, PAGE, theory)

    mixed = build("Mixed")
    entries = {row[1].strip('"') for row in trees(mixed) if row[0] == "transform"}
    assert {j.removeprefix("Local_Start_") for j in entries if j.startswith("Local_Start_")} == {
        "seen", "forward", "via", "even", "odd",
    }, entries
    claims(runner, mixed, [
        (f"seen {A}", False), (f"via {A}", False), (f"allowed {A}", True), (f"allowed {B}", False),
        (f"direct {B}", True), (f"indirect {A} {A}", True), (f"indirect {A} {B}", False),
        ("outer", True), ("inner", False), (f"leak {A}", False),
        (f'parity {A} ("Box" ("Box" ("Box" {A})))', True),
        (f'parity {A} ("Box" ("Box" {A}))', False),
    ])
    for x, ok in ((A, True), (B, False)):
        focus = f'(focus "T" (e. ("Box" {x})) (r. (@ (answer (@apply r unit)))))'
        assert ask(runner, mixed, focus) == (trees(x) if ok else [])
        claims(runner, mixed, [(f'one ("Box" {x}) {x}', ok)])
    claims(runner, build("Negative"), [
        (f"missing {A}", True), (f"differs {A} {A}", False), (f"differs {A} {B}", True),
        (f"outside {A}", True),
    ])
    proofs(binary, runner, work)
    inherited = compile_module(binary, work, PAGE.with_name("judgment_assumptions.module"), "Inherited")
    claims(runner, inherited, [
        ("single", True), ("together", True), ("escape", False), ("choose", False),
        ("nested", True), ("wrongScope", False), ("siblings", True), ("twoNames", True),
    ])
    functions = compile_module(binary, work, PAGE.with_name("judgment_assumptions.module"), "Functions")
    # f[v] can be solved by the identity. A closed x cannot capture v.
    claims(runner, functions, [("uniform", True), ("captured", False), ("escape", False)])
    print("Public, nested, recursive, absent and proof-parameter calls agreed")
    claims(runner, build("Formed"), [
        (f'same {A} {A} ("Here")', True), (f'same {A} {B} ("Here")', False),
        (f'locally {A} ("Here")', True), (f'locally {B} ("Here")', False),
        (f'locally {A} ("There")', False),
    ])
    standalone = compile_module(binary, work, PAGE.with_name("formation_equations.module"), "Base")
    claims(runner, standalone, [
        ('convertible ("Left") ("Right") ("Here")', True),
        ('convertible ("Left") ("Other") ("Here")', False),
        ('convertible ("Left") ("Right") ("There")', False),
        ('convertible ("Wrap" ("Left")) ("Wrap" ("Right")) ("Here")', True),
        ('convertible ("Right") ("Left") ("Here")', True),
        ('convertible ("Left") ("Alias") ("Here")', True),
        ('convertible ("Right") ("Alias") ("Here")', False),
    ])
    claims(runner, build("Guarded"), [
        (f"unbox {A}", False), (f"attempt {A} {A}", True), (f"attempt {A} {B}", False),
        (f"computed {A} {A}", True), (f"computed {A} {B}", False),
        ('scoped', True), ('captured', False),
        (f"path {A}", True), (f"path {B}", False),
    ])
    equation = build("Equality")
    # Only the matching fact enables both directions of the finite equation cycle.
    assert ask(runner, equation, f"(goal (applied {A}) (@ (answer yes)))", cycle=True) == ["yes"]
    claims(runner, equation, [(f"applied {B}", False), (f"equiv {A} {B}", False)])
    bound_functions = build("Functions")
    for first, last in product("ab", repeat=2):
        x, y = (f'("Var" ((Free "Name") "{v}"))' for v in (first, last))
        value = f'("Check" ("Fn" (f. (@apply f {x} {y}))))'
        req = f'(focus "Term" (e. {value}) (r. (@ (answer (@apply r unit)))))'
        assert ask(runner, bound_functions, req) == (trees('("Ok")') if first == last == "b" else [])
    print("Guarded steps and conditional formed laws agreed")


if __name__ == "__main__":
    main()
