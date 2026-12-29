#!/usr/bin/env python3
"""Exercise first-answer allowances using the same Transform runner as ordinary modules."""

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from transform_program import ROOT, compile_module, trees

PAGE = Path(__file__).with_name("transform_allowances.module").resolve()
LEAN = ROOT / "langdef/lean/LeanComputation.module"
A, B, C = '("A")', '("B")', '("C")'


def number(n):
    return '("S" ' * n + A + ')' * n


def run(command, program, request, budget):
    proc = subprocess.run([*command, "/dev/stdin"], text=True, capture_output=True, timeout=30,
                          input=f"(budget {budget})\n{program}\n{request}\n")
    assert proc.returncode == 0 and not proc.stderr, (request, proc.stderr, proc.stdout[-200:])
    *rows, end = trees(proc.stdout)
    assert end[0] == "explored" and ["cycle", "false"] in end, (request, end)
    stats = dict(end[1:])
    return [out[1:] for out in rows if out[0] == "outcome"], stats["finished"] == "true", int(stats["work"])


def question(call):
    return f'(goal ({call}) (@ (answer {"$r" if "$r" in call else "yes"})))'


def check(runner, program, call, expected, *, limit=20000, finished=True):
    rows, complete, work = run([runner], program, question(call), limit)
    answers = [atom[1] for branch in rows for atom in branch if atom[0] == "answer"]
    assert complete == finished and sorted(answers) == sorted(trees(expected)), (call, answers, complete, work)
    if finished and not expected:
        # A stuck continuation with a pending answer is no evidence of exhaustion.
        assert rows == [[["failed", "normal"]]], (call, rows)
    return work


def bills(binary, runner, work):
    target = work / "billed.tcalc"
    target.unlink(missing_ok=True)
    policy = "(inferences (bill 1))"
    code = f'''!(import! &self "lib/tcalc_gslt_computed.metta")
!(case (gslt:prices (gslt:compile-computing {json.dumps(str(PAGE))} "Main" LNil "Longer")
      (gslt:tuple-list ({policy})))
  (((Compiled $rules $n $text) (fs:write {json.dumps(str(target))} $text)) ($other $other)))'''
    proc = subprocess.run([binary, "--lang", "petta", "--profile", "extended", "-e", code],
                          cwd=ROOT, text=True, capture_output=True, timeout=40)
    assert proc.returncode == 0 and not proc.stderr and target.exists(), proc
    program = target.read_text()

    def charges(name, n, result):
        request = question(f"{name} {number(n)} $r")
        rows, complete, _ = run([runner], program, f"(account q {request})", 30000)
        [out] = rows
        assert complete and ["account", "q", ["answer", trees(result)[0]]] in out, (request, rows)
        return Counter(json.loads(r[2]) for r in out if r[:2] == ["bill", "q"] and r[3] == "1")

    # The first ten charges include the rule itself. Its calls share
    # that clock. A later successful rule cancels the suspended task.
    assert charges("race", 8, B) == Counter(Early=1, Count=8, Done=1)
    assert charges("race", 9, C) == Counter(Early=1, Count=9, Late=1)
    # A failed later rule returns to the saved call, so the first
    # nine decrements appear exactly once in the full derivation.
    assert charges("wait", 32, B) == Counter(Slow=1, Count=32, Other=1, Done=1)
    print("Billed source firings agree at, beyond and after resuming from the allowance")


def controls(binary, runner, work):
    def build(strategy):
        return compile_module(binary, work, PAGE, "Main", strategy=strategy,
                              destination=work / f"{strategy}.tcalc")

    compile_module(binary, work, PAGE, "Main", strategy="Unknown",
                   invalid=("an allowance is for an inference of the program", "NoClause"))
    domains = compile_module(binary, work, PAGE, "Domains", strategy="Checked")
    for call, answer in ((f"witness {A}", "yes"), (f"witness {B}", "yes"), (f"witness {C}", ""),
                         (f"impossible {A}", ""), ("expressive", "yes"), ("captured", "")):
        check(runner, domains, call, answer)
    timed, longer, ordered = map(build, ("Timed", "Longer", "Ordered"))
    assert "(limited " not in ordered and "(meter " not in ordered
    three = number(3)
    for program in (timed, longer):
        check(runner, program, f"pick {three} $r", C)
        check(runner, program, f"via {three} $r", C)
        check(runner, program, f"wait {number(80)} $r", B)
        check(runner, program, f"wait {C} $r", "")
        check(runner, program, f"asks {three}", "")
        check(runner, program, f"missing {three}", "")
        check(runner, program, f"missing {B}", "", limit=1500, finished=False)
        check(runner, program, f"none {three}", "")
        check(runner, program, f'"empty" {three}', "yes")
    check(runner, ordered, f"pick {three} $r", "", limit=1500, finished=False)
    check(runner, timed, f"race {three} $r", C)
    for program in (longer, ordered):
        check(runner, program, f"race {three} $r", B)
    for program in (timed, ordered):
        check(runner, program, f"fixed {three} $r", B)
        check(runner, program, f"helper {A} $r", A + " " + B)
        check(runner, program, f"comparison {A} $r", A + " " + B)
        check(runner, program, f"selected {A} $r", B)
        for family in ('"inhabited"', "existsVia"):
            check(runner, program, f"{family} {B}", "yes")
            check(runner, program, f"{family} {A}", "")
    for name in ("left", "right"):
        check(runner, timed, f"{name} {A}", "yes")
        check(runner, timed, f"{name} {B}", "", limit=1500, finished=False)
    small, large = (check(runner, timed, f"nested {number(n)}", "yes", limit=220000) for n in (8, 32))
    assert large <= 32 * small, (small, large)
    check(runner, timed, f"together {number(5)}", "yes", limit=40000)
    print(f"Ordered, timed, nested, recursive, all-answer and absence probes agreed. Nested work {small} → {large}")
    bills(binary, runner, work)


def real_kernel(binary, runner, work):
    def build(source, tag):
        return compile_module(binary, work, source, "Kernel", strategy="Answers",
                              destination=work / f"Lean-{tag}.tcalc", limit=180)

    normal = build(LEAN, "Answers")
    labels = {json.loads(row[1]) for row in trees(normal) if row[0] == "transform" and row[1].startswith('"')}
    assert {"Repetition", "DeclareTexts", "Rounds", "Euclid", "Halves", "Halvings", "DeclareEncoding"} <= labels
    for name in ("helper", "comparison", "equality"):
        assert f"search.offer.Local_call_{name}" in labels
        assert f"search.select.Local_call_{name}" not in labels
        assert f"search.select.{name}" not in labels
    text = LEAN.read_text()
    assert text.count("MeetsParts: 2000;") == 1
    with TemporaryDirectory(dir=work) as folder:
        source = Path(folder) / LEAN.name
        for other in LEAN.parent.glob("*.module"):
            if other != LEAN:
                (source.parent / other.name).symlink_to(other)
        source.write_text(text.replace("MeetsParts: 2000;", "MeetsParts: 1;"))
        early = build(source, "Early")
    kind = '("lean:sort" ("lean:zero"))'
    expected = '("lean:sort" ("lean:succ" ("lean:zero")))'
    request = f"meets {kind} {kind} $r"
    for program in (normal, early):
        check(runner, program, f"type {kind} $r", expected)
        check(runner, program, 'sum ("Zero") ("Odd" ("Zero")) $r', '("Odd" ("Zero"))')
    original = check(runner, normal, request, expected)
    shorter = check(runner, early, request, expected)
    assert shorter < original, (shorter, original)
    check(runner, normal, request, "", limit=shorter, finished=False)
    check(runner, early, request, expected, limit=shorter)
    print(f"Lean Answers, changing only MeetsParts from 2000 to 1 changes meets work {original} → {shorter}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("cetta", "runner", "work"):
        parser.add_argument(arg, type=Path)
    options = parser.parse_args()
    binary, runner, work = options.cetta.resolve(), options.runner.resolve(), options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    controls(binary, runner, work)
    real_kernel(binary, runner, work)


if __name__ == "__main__":
    main()
